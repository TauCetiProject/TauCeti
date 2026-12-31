/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.LinearAlgebra.End.LocallyNilpotent
import TauCeti.LinearAlgebra.End.Prod
import TauCeti.LinearAlgebra.End.TensorProduct
import TauCeti.LinearAlgebra.JordanChevalley.LocallyFinite
import TauCeti.LinearAlgebra.Semisimple

/-!
# Functoriality of the additive Jordan–Chevalley decomposition

Over a perfect field, a locally finite endomorphism of a vector space is in a unique way the sum
`n + s` of a locally nilpotent endomorphism `n` and a semisimple endomorphism `s` that commute
(`Module.End.IsLocallyFinite.exists_locallyNilpotent_isSemisimple`,
`Module.End.locallyNilpotent_isSemisimple_unique`). In finite dimension this is the
Jordan–Chevalley decomposition of an arbitrary endomorphism. This file shows that the two summands
are functorial: a linear map that intertwines `n + s` with `n' + s'` also intertwines `n` with `n'`
and `s` with `s'`. The map need be neither injective nor surjective.

The same holds for the way in which Lie algebra elements act on tensor products. If
`f : V ⊗ W → U` intertwines `(n + s) ⊗ 1 + 1 ⊗ (n' + s')` with `n'' + s''`, then it intertwines the
nilpotent parts in the same sense, and the semisimple parts.

These are the additive versions of the results on automorphisms in
`TauCeti.LinearAlgebra.JordanChevalley.Functoriality` and
`TauCeti.LinearAlgebra.JordanChevalley.TensorProduct`. The dimension of the vector spaces can be
infinite.

## Main results

* `Module.End.IsSemisimple.baseChange`: over a perfect field, a semisimple endomorphism stays
  semisimple after an extension of fields.
* `Module.End.isSemisimple_add_of_commute`: over a perfect field, the sum of two commuting
  semisimple endomorphisms is semisimple.
* `Module.End.comp_eq_comp_of_locallyNilpotent_of_isSemisimple`: linear maps that intertwine two
  endomorphisms intertwine their nilpotent parts and their semisimple parts.
* `Module.End.comp_rTensor_add_lTensor_eq_comp_of_locallyNilpotent_of_isSemisimple`: the version for
  linear maps out of a tensor product.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§4.2–4.3.
-/

public section

open scoped TensorProduct

namespace Module.End

variable {K V W U : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

/-- **Semisimplicity is preserved by extension of a perfect field**, in any dimension. The converse,
which holds over every field, is `Module.End.IsSemisimple.of_baseChange`. -/
theorem IsSemisimple.baseChange {f : End K V} (hf : f.IsSemisimple) (L : Type*) [Field L]
    [Algebra K L] : IsSemisimple (LinearMap.baseChange L f) := by
  -- `L ⊗ V` is the sum of the images of `L ⊗ p v` for finite-dimensional stable subspaces `p v`.
  choose p hp hfg hv using isLocallyFinite_bot_iff.mp hf.isLocallyFinite
  let i (v : V) := (p v).subtype.baseChange L
  have hi (v : V) : i v ∘ₗ (f.restrict (hp v)).baseChange L = f.baseChange L ∘ₗ i v := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    exact congrArg (LinearMap.baseChange L) (LinearMap.subtype_comp_restrict (hp v))
  have hr (v : V) : LinearMap.range (i v) ∈ invtSubmodule (f.baseChange L) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, LinearMap.congr_fun (hi v) x⟩
  refine isSemisimple_of_iSup_eq_top _ hr (fun v ↦ ?_) (eq_top_iff.mpr fun x _ ↦ ?_)
  · -- On a finite-dimensional subspace the minimal polynomial is separable, so it stays squarefree.
    have : FiniteDimensional K (p v) := .of_fg (hfg v)
    have h := (PerfectField.separable_iff_squarefree.mpr
      (hf.restrict (hp v)).minpoly_squarefree).map (f := algebraMap K L)
    have hs : IsSemisimple ((f.restrict (hp v)).baseChange L) := by
      refine isSemisimple_of_squarefree_aeval_eq_zero h.squarefree ?_
      have h₀ := Polynomial.aeval_algHom_apply (baseChangeHom K L (p v)) (f.restrict (hp v))
        (minpoly K (f.restrict (hp v)))
      rw [minpoly.aeval, map_zero] at h₀
      rwa [Polynomial.aeval_map_algebraMap]
    exact hs.of_surjective (i v).rangeRestrict (i v).surjective_rangeRestrict
      (LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (hi v) x))
  · induction x using TensorProduct.inductionOn with
    | tmul a v => exact Submodule.mem_iSup_of_mem v ⟨a ⊗ₜ ⟨v, hv v⟩, by simp [i]⟩
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

/-- The sum of two commuting semisimple endomorphisms over a perfect field is semisimple, in any
dimension. Mathlib's `Module.End.IsSemisimple.add_of_commute` is the finite-dimensional case. -/
theorem isSemisimple_add_of_commute {f g : End K V} (hf : f.IsSemisimple) (hg : g.IsSemisimple)
    (h : Commute f g) : (f + g).IsSemisimple := by
  refine isSemisimple_of_forall_exists_isSemisimple_restrict fun v ↦ ?_
  obtain ⟨N, hNf, hNg, hN, hv⟩ := IsLocallyFinite.exists_fg_mem_invtSubmodule_of_commute h
    hf.isLocallyFinite hg.isLocallyFinite (Submodule.fg_span_singleton v)
  have : FiniteDimensional K N := .of_fg hN
  have hc : Commute (f.restrict hNf) (g.restrict hNg) :=
    LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun h.eq (x : V))
  have hs : IsSemisimple (f.restrict hNf + g.restrict hNg) :=
    (hf.restrict hNf).add_of_commute hc (hg.restrict hNg)
  exact ⟨N, fun x hx ↦ add_mem (hNf hx) (hNg hx),
    (Submodule.span_singleton_le_iff_mem _ _).mp hv, hs⟩

/-- **The additive Jordan–Chevalley decomposition is functorial.** A linear map that intertwines
two endomorphisms over a perfect field also intertwines their nilpotent parts and their semisimple
parts. -/
theorem comp_eq_comp_of_locallyNilpotent_of_isSemisimple {n s : End K V} {n' s' : End K W}
    (hn : ∀ v, ∃ k : ℕ, (n ^ k) v = 0) (hs : s.IsSemisimple) (hc : Commute n s)
    (hn' : ∀ w, ∃ k : ℕ, (n' ^ k) w = 0) (hs' : s'.IsSemisimple) (hc' : Commute n' s')
    {f : V →ₗ[K] W} (hf : f ∘ₗ (n + s) = (n' + s') ∘ₗ f) :
    f ∘ₗ n = n' ∘ₗ f ∧ f ∘ₗ s = s' ∘ₗ f := by
  have key : f ∘ₗ s = s' ∘ₗ f := by
    -- The graph of `f` is stable under `(n + s) × (n' + s')`, hence under its semisimple part.
    have hF : f.graph ∈ invtSubmodule (n.prodMap n' + s.prodMap s') := by
      rintro ⟨x, y⟩ hxy
      obtain rfl : y = f x := (LinearMap.mem_graph_iff f _).mp hxy
      exact (LinearMap.mem_graph_iff f _).mpr (LinearMap.congr_fun hf x).symm
    have hns : Commute (n.prodMap n') (s.prodMap s') := by
      rw [commute_iff_eq, LinearMap.prodMap_mul, LinearMap.prodMap_mul, hc.eq, hc'.eq]
    have h := (hs.prodMap hs').mem_invtSubmodule_of_mem_add (fun ⟨v, w⟩ ↦ ?_) hns hF
    · ext x
      exact ((LinearMap.mem_graph_iff f _).mp
        (h ((LinearMap.mem_graph_iff f (x, f x)).mpr rfl))).symm
    · obtain ⟨k, hk⟩ := hn v
      obtain ⟨l, hl⟩ := hn' w
      refine ⟨max k l, ?_⟩
      rw [prodMap_pow, LinearMap.prodMap_apply, pow_map_zero_of_le (le_max_left k l) hk,
        pow_map_zero_of_le (le_max_right k l) hl, Prod.mk_zero_zero]
  refine ⟨?_, key⟩
  rw [LinearMap.comp_add, LinearMap.add_comp, key] at hf
  exact add_right_cancel hf

/-- **The additive Jordan–Chevalley decomposition is compatible with tensor products.** Suppose that
a linear map `f : V ⊗ W → U` over a perfect field intertwines `x ⊗ 1 + 1 ⊗ y` with `z`, where `x`,
`y` and `z` are endomorphisms of `V`, `W` and `U`. Then the same holds for the nilpotent parts of
`x`, `y` and `z`, and for their semisimple parts. -/
theorem comp_rTensor_add_lTensor_eq_comp_of_locallyNilpotent_of_isSemisimple
    {n s : End K V} {n' s' : End K W} {n'' s'' : End K U}
    (hn : ∀ v, ∃ k : ℕ, (n ^ k) v = 0) (hs : s.IsSemisimple) (hc : Commute n s)
    (hn' : ∀ w, ∃ k : ℕ, (n' ^ k) w = 0) (hs' : s'.IsSemisimple) (hc' : Commute n' s')
    (hn'' : ∀ u, ∃ k : ℕ, (n'' ^ k) u = 0) (hs'' : s''.IsSemisimple) (hc'' : Commute n'' s'')
    {f : V ⊗[K] W →ₗ[K] U}
    (hf : f ∘ₗ ((n + s).rTensor W + (n' + s').lTensor V) = (n'' + s'') ∘ₗ f) :
    f ∘ₗ (n.rTensor W + n'.lTensor V) = n'' ∘ₗ f ∧
      f ∘ₗ (s.rTensor W + s'.lTensor V) = s'' ∘ₗ f := by
  refine comp_eq_comp_of_locallyNilpotent_of_isSemisimple ?_ ?_ ?_ hn'' hs'' hc'' ?_
  · refine exists_pow_add_apply_eq_zero_of_commute (commute_rTensor_lTensor n n')
      (exists_pow_apply_eq_zero_of_tmul fun x y ↦ (hn x).imp fun k hk ↦ ?_)
      (exists_pow_apply_eq_zero_of_tmul fun x y ↦ (hn' y).imp fun k hk ↦ ?_)
    · rw [LinearMap.rTensor_pow, LinearMap.rTensor_tmul, hk, TensorProduct.zero_tmul]
    · rw [LinearMap.lTensor_pow, LinearMap.lTensor_tmul, hk, TensorProduct.tmul_zero]
  · exact isSemisimple_add_of_commute hs.rTensor hs'.lTensor (commute_rTensor_lTensor s s')
  · have h : Commute (n.rTensor W) (s.rTensor W) := by simpa using hc.map (rTensorAlgHom K V W)
    have h' : Commute (n'.lTensor V) (s'.lTensor V) := by simpa using hc'.map (lTensorAlgHom K W V)
    exact (h.add_right (commute_rTensor_lTensor n s')).add_left
      ((commute_rTensor_lTensor s n').symm.add_right h')
  · rw [← hf, LinearMap.rTensor_add, LinearMap.lTensor_add, add_add_add_comm]

end Module.End
