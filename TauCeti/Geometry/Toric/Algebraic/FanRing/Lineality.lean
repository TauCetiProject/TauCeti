/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Geometry.Toric.Algebraic.FanRing.Basic

import Mathlib.Algebra.MonoidAlgebra.Module
import TauCeti.Algebra.Group.Submonoid.Prod

/-!
# The monoid ring of a fan with lineality

The cones of a fan need not be strictly convex: the localization of a fan at one of its cones, for
instance, consists of cones which all contain the span of that cone. If the lattice `N` splits as
`L ⊕ Q` with `L` contained in every cone, then the cones are the preimages of their slices by `Q`,
and the monoid ring of the fan is `R[L] ⊗ R[Σ']`, for the fan `Σ'` of these slices. So its spectrum
is the product of the torus with character lattice `L` and the spectrum of the ring of `Σ'`.

## Main declarations

* `TauCeti.Toric.slices`: the slices of a family of submonoids of `N ≃ L × Q` by `Q`.
* `TauCeti.Toric.MeetInFaces.slices`: the slices of a family meeting in faces meet in faces.
* `TauCeti.Toric.FanRing.tensorEquiv`: the isomorphism `FanRing R C ≃ R[L] ⊗ FanRing R C'` for the
  family `C'` of slices, when `L` lies in every member of `C`.

## References

* K. Chan, N. C. Leung, Z. N. Ma, *Smoothing, scattering and a conjecture of Fukaya*, Forum Math.
  Pi **13** (2025), arXiv:2205.09926v4, §2.3.
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti.Toric

section Slices

variable {N L Q : Type*} [AddCommMonoid N] [AddCommMonoid L] [AddCommMonoid Q]
  {C : Set (AddSubmonoid N)}

/-- The slices `σ ∩ Q` of the members `σ` of a family of submonoids of a commutative monoid `N`
with a splitting `L × Q ≃ N`. For a fan whose cones all contain `L`, these are the lattice points
of the quotient fan. -/
def slices (e : L × Q ≃+ N) (C : Set (AddSubmonoid N)) : Set (AddSubmonoid Q) :=
  AddSubmonoid.comap (e.toAddMonoidHom.comp (AddMonoidHom.inr L Q)) '' C

theorem mem_slices_iff {e : L × Q ≃+ N} {τ : AddSubmonoid Q} : τ ∈ slices e C ↔
    ∃ σ ∈ C, σ.comap (e.toAddMonoidHom.comp (AddMonoidHom.inr L Q)) = τ :=
  Iff.rfl

theorem comap_mem_slices (e : L × Q ≃+ N) {σ : AddSubmonoid N} (hσ : σ ∈ C) :
    σ.comap (e.toAddMonoidHom.comp (AddMonoidHom.inr L Q)) ∈ slices e C :=
  Set.mem_image_of_mem _ hσ

/-- To quantify over the slices is to quantify over the members of the family. -/
theorem forall_mem_slices {e : L × Q ≃+ N} {P : AddSubmonoid Q → Prop} :
    (∀ τ ∈ slices e C, P τ) ↔
      ∀ σ ∈ C, P (σ.comap (e.toAddMonoidHom.comp (AddMonoidHom.inr L Q))) :=
  Set.forall_mem_image

/-- The slices of a family of submonoids meeting in faces meet in faces. -/
theorem MeetInFaces.slices (hC : MeetInFaces C) (e : L × Q ≃+ N) : MeetInFaces (slices e C) :=
  hC.image_comap _

end Slices

namespace FanRing

variable {R N L Q : Type*} [CommRing R] [AddCommMonoid N] [AddCommGroup L] [AddCommMonoid Q]
  {C : Set (AddSubmonoid N)} (e : L × Q ≃+ N) (h : ∀ σ ∈ C, ∀ l : L, e (l, 0) ∈ σ)

/-- The homomorphism `z^(l, q) ↦ z^l ⊗ z^q` underlying `FanRing.tensorEquiv`. -/
private def toTensor : FanRing R C →ₐ[R] AddMonoidAlgebra R L ⊗[R] FanRing R (slices e C) :=
  lift (fun p ↦ AddMonoidAlgebra.single (e.symm p).1 1 ⊗ₜ monomial R (slices e C) (e.symm p).2)
    (by simp [← AddMonoidAlgebra.one_def, Algebra.TensorProduct.one_def])
    (fun p hp ↦ by
      rw [monomial_eq_zero, TensorProduct.tmul_zero]
      refine forall_mem_slices.2 fun σ hσ hq ↦ hp σ hσ ?_
      rw [← e.apply_symm_apply p]
      exact (AddSubmonoid.map_mem_iff_map_zero_snd_mem (h σ hσ) _).2 hq)
    (fun σ hσ p hp q hq ↦ by
      rw [← e.apply_symm_apply p, AddSubmonoid.map_mem_iff_map_zero_snd_mem (h σ hσ)] at hp
      rw [← e.apply_symm_apply q, AddSubmonoid.map_mem_iff_map_zero_snd_mem (h σ hσ)] at hq
      rw [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single,
        monomial_mul_monomial (comap_mem_slices e hσ) hp hq]
      simp)
    (fun p q hpq ↦ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, monomial_mul_monomial_eq_zero,
        TensorProduct.tmul_zero]
      refine forall_mem_slices.2 fun σ hσ hp hq ↦ hpq σ hσ ?_ ?_
      · rw [← e.apply_symm_apply p]
        exact (AddSubmonoid.map_mem_iff_map_zero_snd_mem (h σ hσ) _).2 hp
      · rw [← e.apply_symm_apply q]
        exact (AddSubmonoid.map_mem_iff_map_zero_snd_mem (h σ hσ) _).2 hq)

/-- The homomorphism `z^l ↦ z^(l, 0)` on the monoid algebra of the lineality. -/
private def ofLineality : AddMonoidAlgebra R L →ₐ[R] FanRing R C :=
  AddMonoidAlgebra.lift R (FanRing R C) L
    { toFun l := monomial R C (e (l.toAdd, 0))
      map_one' := by simp [← Prod.zero_eq_mk]
      map_mul' l m := by
        rcases C.eq_empty_or_nonempty with rfl | ⟨σ, hσ⟩
        · exact Subsingleton.elim _ _
        · rw [monomial_mul_monomial hσ (h σ hσ _) (h σ hσ _), ← map_add]
          simp }

/-- The homomorphism `z^q ↦ z^(0, q)` on the monoid ring of the fan of slices. -/
private def ofSlices : FanRing R (slices e C) →ₐ[R] FanRing R C :=
  lift (fun q ↦ monomial R C (e (0, q)))
    (by simp [← Prod.zero_eq_mk])
    (fun q hq ↦ monomial_eq_zero (forall_mem_slices.1 hq))
    (forall_mem_slices.2 fun σ hσ p hp q hq ↦ by
      rw [monomial_mul_monomial (p := e (0, p)) (q := e (0, q)) hσ hp hq, ← map_add]
      simp)
    (fun p q hpq ↦ monomial_mul_monomial_eq_zero (forall_mem_slices.1 hpq))

/-- The monoid ring of a fan whose members all contain the summand `L` of the lattice
`N ≃ L × Q` is the tensor product of the monoid algebra of `L` with the monoid ring of the fan of
slices, by `z^(l, q) ↦ z^l ⊗ z^q`. This needs no condition on how the members meet. -/
def tensorEquiv : FanRing R C ≃ₐ[R] AddMonoidAlgebra R L ⊗[R] FanRing R (slices e C) :=
  .ofAlgHom (toTensor e h)
    (Algebra.TensorProduct.lift (ofLineality e h) (ofSlices e) fun _ _ ↦ .all _ _)
    (by
      refine Algebra.TensorProduct.ext (AddMonoidAlgebra.algHom_ext' ?_ ?_) (algHom_ext ?_)
      · ext l
        simp [toTensor, ofLineality]
      · ext
      · intro _ _ q _
        simp [toTensor, ofSlices, ← AddMonoidAlgebra.one_def])
    (algHom_ext fun σ hσ p hp ↦ by
      have hp' := (AddSubmonoid.map_mem_iff_map_zero_snd_mem (h σ hσ) (e.symm p)).1
        (by simpa using hp)
      simp only [toTensor, ofLineality, ofSlices, AlgHom.comp_apply, lift_monomial,
        Algebra.TensorProduct.lift_tmul, AddMonoidAlgebra.lift_single, AlgHom.id_apply]
      simp [monomial_mul_monomial hσ (h σ hσ _) hp', ← map_add])

@[simp]
theorem tensorEquiv_monomial (p : L × Q) : tensorEquiv (R := R) e h (monomial R C (e p)) =
    AddMonoidAlgebra.single p.1 1 ⊗ₜ monomial R (slices e C) p.2 := by
  simp [tensorEquiv, toTensor]

@[simp]
theorem tensorEquiv_symm_tmul_monomial (l : L) (q : Q) :
    (tensorEquiv (R := R) e h).symm
      (AddMonoidAlgebra.single l 1 ⊗ₜ monomial R (slices e C) q) = monomial R C (e (l, q)) := by
  rw [AlgEquiv.symm_apply_eq, tensorEquiv_monomial]

@[simp]
theorem tensorEquiv_symm_tmul_one (l : L) : (tensorEquiv (R := R) e h).symm
    (AddMonoidAlgebra.single l 1 ⊗ₜ 1) = monomial R C (e (l, 0)) := by
  rw [← monomial_zero, tensorEquiv_symm_tmul_monomial]

@[simp]
theorem tensorEquiv_symm_one_tmul (q : Q) : (tensorEquiv (R := R) e h).symm
    (1 ⊗ₜ monomial R (slices e C) q) = monomial R C (e (0, q)) := by
  rw [AddMonoidAlgebra.one_def, tensorEquiv_symm_tmul_monomial]

end FanRing

end TauCeti.Toric
