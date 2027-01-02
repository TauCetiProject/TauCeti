/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import TauCeti.Algebra.Lie.CartanInvolution.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The isotropy representation of `𝔨` on `𝔭`

Let `θ` be a Cartan involution of a Lie algebra `L` over an ordered field, with Cartan decomposition
`L = 𝔨 ⊕ 𝔭`. The fixed subalgebra `𝔨` acts on `𝔭` by `ad`. When `θ` is the differential of a Cartan
involution of a real Lie group `G` with fixed subgroup `K`, so that `𝔨` is the Lie algebra of `K`,
this is the differential of the isotropy representation of `K` on the tangent space `𝔭` of the
symmetric space `G ⧸ K` at its base point.

Every `𝔨`-stable subspace `V` of `𝔭` is cut out of `𝔭` by an ideal of `L`, namely `V + [V, V]`.
Indeed, let `W` be the Killing-orthogonal complement of `V` in `𝔭`. For `v ∈ V`, `w ∈ W` and
`z ∈ 𝔨` we have `B([z, v], w) = 0` because `[z, v] ∈ V`, so `[v, w] = 0` by
`LieEquiv.IsCartanInvolution.lie_eq_zero_of_killingForm_lie_lie_eq_zero`. So `[V, W] = 0`, and
the Jacobi identity shows that `V + [V, V]` is stable under `𝔨`, `V` and `W`, which together span
`L`. Since `[V, V] ⊆ 𝔨`, this ideal meets `𝔭` in `V`.

Consequently, for a simple `L` the only `𝔨`-stable subspaces of `𝔭` are `0` and `𝔭`. This holds
whether or not `𝔭 = 0`. When `𝔭 ≠ 0`, that is, for a real simple Lie algebra of noncompact type,
it says that the representation of `𝔨` on `𝔭` is irreducible: this is the irreducibility of the
isotropy representation of an irreducible Riemannian symmetric space of noncompact type. When
`𝔭 = 0` (the compact case) the representation is zero, and is not irreducible.

## Main results

* `LieEquiv.IsCartanInvolution.exists_lieIdeal_inf_cartanP_eq`: every `𝔨`-stable subspace of `𝔭`
  is the intersection of `𝔭` with an ideal.
* `LieEquiv.IsCartanInvolution.eq_bot_or_eq_cartanP_of_forall_lie_mem`: for simple `L`, the only
  `𝔨`-stable subspaces of `𝔭` are `0` and `𝔭`.

## References

* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter VIII, §5,
  Proposition 5.1.
* J.-H. Eschenburg, *Lecture Notes on Symmetric Spaces*, §7.
-/

public section

open LieAlgebra LieModule

namespace LieEquiv.IsCartanInvolution

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {θ : L ≃ₗ⁅K⁆ L}

/-- For a subspace `V` of `𝔭`, the Lie algebra is spanned by `𝔨`, `V` and the Killing-orthogonal
complement of `V` in `𝔭`. -/
private theorem fixedSubalgebra_sup_sup_orthogonal_inf_cartanP (hθ : θ.IsCartanInvolution)
    {V : Submodule K L} (hV : V ≤ θ.cartanP) :
    θ.toLieHom.fixedSubalgebra.toSubmodule ⊔ V ⊔ (killingForm K L).orthogonal V ⊓ θ.cartanP =
      ⊤ := by
  have := hθ.finiteDimensional
  have hcompl := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
    (LieModule.traceForm_isSymm K L L).isRefl (hθ.nondegenerate_killingForm_restrict hV)
  rw [sup_assoc, ← sup_inf_assoc_of_le _ hV, hcompl.sup_eq_top, top_inf_eq,
    hθ.isCompl_fixedSubalgebra_cartanP.sup_eq_top]

/-- **Every `𝔨`-stable subspace of `𝔭` is cut out by an ideal.** For a Cartan involution `θ` and a
subspace `V` of `𝔭` stable under `ad 𝔨`, there is an ideal `I` of `L` with `I ∩ 𝔭 = V`. -/
theorem exists_lieIdeal_inf_cartanP_eq (hθ : θ.IsCartanInvolution) {V : Submodule K L}
    (hV : V ≤ θ.cartanP) (hVk : ∀ z ∈ θ.toLieHom.fixedSubalgebra, ∀ y ∈ V, ⁅z, y⁆ ∈ V) :
    ∃ I : LieIdeal K L, LieSubmodule.toSubmodule I ⊓ θ.cartanP = V := by
  set 𝔨 := θ.toLieHom.fixedSubalgebra
  set W := (killingForm K L).orthogonal V ⊓ θ.cartanP
  set S := Submodule.map₂ (LieAlgebra.ad K L : L →ₗ[K] Module.End K L) V V
  have hS𝔨 : S ≤ 𝔨.toSubmodule := Submodule.map₂_le.2 fun x hx y hy ↦
    lie_mem_fixedSubalgebra_of_mem_cartanP (hV hx) (hV hy)
  have hbr {x y : L} (hx : x ∈ V) (hy : y ∈ V) : ⁅x, y⁆ ∈ S :=
    Submodule.apply_mem_map₂ _ hx hy
  -- `[V, W] = 0`, since `B([z, v], w) = 0` for `z ∈ 𝔨`, `v ∈ V` and `w ∈ W`
  have hWV {v w : L} (hv : v ∈ V) (hw : w ∈ W) : ⁅w, v⁆ = 0 := by
    rw [← lie_skew, hθ.lie_eq_zero_of_killingForm_lie_lie_eq_zero (hV hv) hw.2 <|
      (LinearMap.BilinForm.mem_orthogonal_iff.1 hw.1) _ <|
        hVk _ (lie_mem_fixedSubalgebra_of_mem_cartanP (hV hv) hw.2) v hv, neg_zero]
  -- `ad x` preserves `V + [V, V]` as soon as it maps `V` and `[V, V]` into it
  have hstab {x : L} (hV' : ∀ y ∈ V, ⁅x, y⁆ ∈ V ⊔ S) (hS' : ∀ a ∈ V, ∀ b ∈ V, ⁅x, ⁅a, b⁆⁆ ∈ V ⊔ S)
      {y : L} (hy : y ∈ V ⊔ S) : ⁅x, y⁆ ∈ V ⊔ S :=
    sup_le (c := (V ⊔ S).comap (LieAlgebra.ad K L x)) hV' (Submodule.map₂_le.2 hS') hy
  -- this holds for `x` in `𝔨`, `V` and `W`, which together span `L`
  have hlie {x y : L} (hy : y ∈ V ⊔ S) : ⁅x, y⁆ ∈ V ⊔ S := by
    obtain ⟨_, hzv, w, hw, rfl⟩ := Submodule.mem_sup.1
      (fixedSubalgebra_sup_sup_orthogonal_inf_cartanP hθ hV ▸ Submodule.mem_top (x := x))
    obtain ⟨z, hz, v, hv, rfl⟩ := Submodule.mem_sup.1 hzv
    rw [add_lie, add_lie]
    refine add_mem (add_mem ?_ ?_) ?_
    · refine hstab (fun y hy ↦ Submodule.mem_sup_left (hVk z hz y hy)) (fun a ha b hb ↦ ?_) hy
      rw [leibniz_lie]
      exact Submodule.mem_sup_right (add_mem (hbr (hVk z hz a ha) hb) (hbr ha (hVk z hz b hb)))
    · refine hstab (fun y hy ↦ Submodule.mem_sup_right (hbr hv hy)) (fun a ha b hb ↦ ?_) hy
      rw [← lie_skew]
      exact Submodule.mem_sup_left (neg_mem (hVk _ (hS𝔨 (hbr ha hb)) v hv))
    · refine hstab (fun y hy ↦ by rw [hWV hy hw]; exact zero_mem _) (fun a ha b hb ↦ ?_) hy
      rw [leibniz_lie, hWV ha hw, hWV hb hw, zero_lie, lie_zero, add_zero]
      exact zero_mem _
  -- since `[V, V] ⊆ 𝔨`, the ideal `V + [V, V]` meets `𝔭` in `V`
  refine ⟨{ toSubmodule := V ⊔ S, lie_mem := hlie }, ?_⟩
  rw [LieSubmodule.toSubmodule_mk, sup_inf_assoc_of_le _ hV,
    (hθ.isCompl_fixedSubalgebra_cartanP.disjoint.mono_left hS𝔨).eq_bot, sup_bot_eq]

/-- **The `𝔨`-stable subspaces of `𝔭` for a simple Lie algebra.** For a Cartan involution of a
simple Lie algebra, the only subspaces of `𝔭` stable under `ad 𝔨` are `0` and `𝔭`. When `𝔭 ≠ 0`
(noncompact type), this is the irreducibility of the isotropy representation. -/
theorem eq_bot_or_eq_cartanP_of_forall_lie_mem [IsSimple K L] (hθ : θ.IsCartanInvolution)
    {V : Submodule K L} (hV : V ≤ θ.cartanP)
    (hVk : ∀ z ∈ θ.toLieHom.fixedSubalgebra, ∀ y ∈ V, ⁅z, y⁆ ∈ V) :
    V = ⊥ ∨ V = θ.cartanP := by
  obtain ⟨I, hI⟩ := hθ.exists_lieIdeal_inf_cartanP_eq hV hVk
  rcases IsSimple.eq_bot_or_eq_top I with rfl | rfl
  · left
    rw [← hI, LieSubmodule.bot_toSubmodule, bot_inf_eq]
  · right
    rw [← hI, LieSubmodule.top_toSubmodule, top_inf_eq]

end LieEquiv.IsCartanInvolution
