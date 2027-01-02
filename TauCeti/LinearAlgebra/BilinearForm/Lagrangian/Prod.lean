/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Lagrangians of orthogonal sums of bilinear forms

Let `B` and `C` be bilinear forms on vector spaces `V` and `W` over a field. Let `L` be a Lagrangian
of the orthogonal sum `B ⊕ C`, and let `N` be a finite-dimensional subspace of `W` equal to its left
orthogonal for `C`, that is, a Lagrangian of the flip of `C`. If `C` is symmetric, this says that
`N` is a Lagrangian of `C`. Then the vectors `v` for which some `(v, n)` with `n ∈ N` lies in `L`
form a Lagrangian of `B`. This is the reduction of `L` by the isotropic subspace `0 × N`, whose left
orthogonal is `V × N`.

Consequently metabolic symmetric forms on finite-dimensional spaces can be cancelled: such a form
which becomes metabolic after adding another metabolic one is itself metabolic. This holds in every
characteristic, including characteristic two, where metabolic forms need not be hyperbolic.
-/

public section

namespace LinearMap.BilinForm

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {B : LinearMap.BilinForm K V} {C : LinearMap.BilinForm K W}

/-- **Cancellation of Lagrangians.** Over a field, let `L` be a Lagrangian of `B ⊕ C` and `N` a
finite-dimensional Lagrangian of the flip of `C`, that is, a subspace equal to its left orthogonal
for `C`. Then the projection of `L ∩ (V × N)` to `V` is a Lagrangian of `B`. -/
theorem IsLagrangian.map_fst_inf_prod {L : Submodule K (V × W)} {N : Submodule K W}
    [FiniteDimensional K N] (hL : (B.prod C).IsLagrangian L) (hN : C.flip.IsLagrangian N) :
    B.IsLagrangian ((L ⊓ Submodule.prod ⊤ N).map (LinearMap.fst K V W)) := by
  have horth : (N.map (LinearMap.inr K V W)).orthogonalBilin (B.prod C).flip =
      Submodule.prod ⊤ N := by
    ext x
    rw [Submodule.mem_prod, hN.mem_iff]
    simp [Submodule.mem_orthogonalBilin]
  have hperp : (L ⊓ Submodule.prod ⊤ N).orthogonalBilin (B.prod C) =
      L ⊔ N.map (LinearMap.inr K V W) := by
    rw [← horth]
    exact (L.orthogonalBilin_inf_orthogonalBilin_flip (B.prod C) _).trans
      (congrArg (· ⊔ _) hL.orthogonal_eq)
  refine ⟨exists_isCompl _, le_antisymm (fun u hu ↦ ?_) ?_⟩
  · have hu' : (u, (0 : W)) ∈ L ⊔ N.map (LinearMap.inr K V W) := by
      rw [← hperp, Submodule.mem_orthogonalBilin]
      intro x hx
      simpa using mem_orthogonal_iff.1 hu x.1 (Submodule.mem_map_of_mem hx)
    obtain ⟨l, hl, _, ⟨n, hn, rfl⟩, h⟩ := Submodule.mem_sup.1 hu'
    obtain ⟨h₁, h₂⟩ : l.1 = u ∧ l.2 + n = 0 := by simpa [Prod.ext_iff] using h
    exact ⟨l, ⟨hl, trivial, eq_neg_of_add_eq_zero_left h₂ ▸ N.neg_mem hn⟩, h₁⟩
  · rintro _ ⟨y, ⟨hyL, -, hyN⟩, rfl⟩
    rw [mem_orthogonal_iff]
    rintro _ ⟨x, ⟨hxL, -, hxN⟩, rfl⟩
    have hxy : C x.2 y.2 = 0 := hN.apply_eq_zero hyN hxN
    simpa [hxy] using hL.apply_eq_zero hxL hyL

end LinearMap.BilinForm
