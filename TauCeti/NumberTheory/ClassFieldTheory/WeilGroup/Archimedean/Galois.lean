/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Complex
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.ArtinMap
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# The Galois quotient of the real Weil group

The map from the real Weil group to the Galois group of the separable closure ℂ of ℝ
is characterized by the action of conjugation on the complex Weil subgroup. It sends
the quaternionic generator to complex conjugation and induces a topological isomorphism
from the quotient by the complex Weil subgroup. This is the map along which the Galois
action on a complex dual group pulls back to the real Weil group.

The two fibres are distinguished by the sign of the reciprocity norm. In particular the
arithmetic Artin symbol of a negative real unit acts by complex conjugation.

## References

* A. Borel, *Automorphic L-functions*, §8.
* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §2.
-/

public section

noncomputable section

open Topology Algebra.IsQuadraticExtension

namespace TauCeti.ClassFieldTheory.WeilGroupReal

/-- The canonical projection of the real Weil group to the real Galois group. -/
def toGalois : WeilGroupReal →ₜ* Gal(ℂ/ℝ) where
  toMonoidHom := lift 1 Complex.conjAe (by simp [sq]) (by simp)
  continuous_toFun := by
    apply (continuous_iff_continuous_comp_includeComplex _).mpr
    rw [lift_comp_includeComplex]
    exact continuous_const

/-- The complex Weil subgroup acts trivially on the separable closure. -/
@[simp]
theorem toGalois_includeComplex (z : WeilGroupComplex) : toGalois (includeComplex z) = 1 := by
  simp [toGalois]

/-- The generator of the other coset acts by complex conjugation. -/
@[simp]
theorem toGalois_j : toGalois j = Complex.conjAe := by
  simp [toGalois]

/-- Conjugation on the complex Weil subgroup is the natural Galois action. -/
theorem mul_includeComplex_mul_inv (w : WeilGroupReal) (z : WeilGroupComplex) :
    w * includeComplex z * w⁻¹ = includeComplex (toGalois w • z) := by
  have h (a : WeilGroupComplex) :
      includeComplex a * includeComplex z * (includeComplex a)⁻¹ = includeComplex z :=
    ((Commute.all a z).map includeComplex).mul_inv_cancel
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_includeComplex_or_j_mul w
  · rw [h, toGalois_includeComplex, one_smul]
  · rw [← MulAut.conj_apply, map_mul, MulAut.mul_apply, MulAut.conj_apply (includeComplex a), h,
      MulAut.conj_apply, j_mul_includeComplex_mul_inv_j]
    rw [map_mul, toGalois_j, toGalois_includeComplex, mul_one]
    -- The action of conjAe on complex units is their star operation.
    congr 1

/-- The projection is trivial precisely on the complex Weil subgroup. -/
theorem toGalois_eq_one_iff {w : WeilGroupReal} :
    toGalois w = 1 ↔ w ∈ includeComplex.range := by
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_includeComplex_or_j_mul w
  · exact iff_of_true (toGalois_includeComplex a) ⟨a, rfl⟩
  · rw [map_mul, toGalois_includeComplex, mul_one, toGalois_j]
    exact iff_of_false conjAe_ne_one (j_mul_includeComplex_notMem_range_includeComplex a)

/-- The kernel of the Galois projection is the image of the complex Weil group. -/
theorem ker_toGalois : toGalois.ker = includeComplex.range :=
  Subgroup.ext fun _ ↦ MonoidHom.mem_ker.trans toGalois_eq_one_iff

/-- The real Galois group is a quotient of the real Weil group. -/
theorem surjective_toGalois : Function.Surjective toGalois := by
  intro σ
  rcases algEquiv_eq_one_or_eq ℝ ℂ conjAe_ne_one σ with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨j, toGalois_j⟩

/-- The projection onto the discrete Galois group is an open quotient map. -/
theorem isOpenQuotientMap_toGalois : IsOpenQuotientMap toGalois :=
  ⟨surjective_toGalois, toGalois.continuous, fun _ _ ↦ isOpen_discrete _⟩

/-- The topological group isomorphism from the quotient by the complex Weil subgroup
to the Galois group of ℂ over ℝ. -/
def quotientEquivGalois : WeilGroupReal ⧸ includeComplex.range ≃ₜ* Gal(ℂ/ℝ) :=
  (Subgroup.quotientContinuousMulEquivOfEq ker_toGalois.symm).trans
    (ContinuousMulEquiv.quotientKerEquivOfSurjective toGalois.toMonoidHom
      isOpenQuotientMap_toGalois.isQuotientMap.isStrictMap surjective_toGalois)

/-- Evaluation of the quotient isomorphism on a representative. -/
@[simp]
theorem quotientEquivGalois_mk (w : WeilGroupReal) :
    quotientEquivGalois (w : WeilGroupReal ⧸ includeComplex.range) = toGalois w := by
  simp [quotientEquivGalois]

/-- The inverse isomorphism sends the Galois image of a Weil element to its coset. -/
@[simp]
theorem quotientEquivGalois_symm_toGalois (w : WeilGroupReal) :
    quotientEquivGalois.symm (toGalois w) = (w : WeilGroupReal ⧸ includeComplex.range) :=
  quotientEquivGalois.symm_apply_eq.mpr (quotientEquivGalois_mk w).symm

/-- The coset corresponding to complex conjugation is represented by `j`. -/
@[simp]
theorem quotientEquivGalois_symm_conjAe :
    quotientEquivGalois.symm Complex.conjAe = (j : WeilGroupReal ⧸ includeComplex.range) := by
  rw [← toGalois_j, quotientEquivGalois_symm_toGalois]

/-- The sign of the reciprocity norm detects the nonidentity Galois element. -/
theorem toGalois_eq_conjAe_iff {w : WeilGroupReal} :
    toGalois w = Complex.conjAe ↔ (norm w : ℝ) < 0 := by
  rw [coe_norm_neg_iff, ← toGalois_eq_one_iff]
  exact ⟨fun h ↦ h.symm ▸ conjAe_ne_one,
    (algEquiv_eq_one_or_eq ℝ ℂ conjAe_ne_one _).resolve_left⟩

/-- A representative of the arithmetic Artin symbol acts by conjugation exactly for
negative real units. -/
theorem toGalois_eq_conjAe_iff_of_localWeilArtinEquiv {w : WeilGroupReal} {x : ℝˣ}
    (h : localWeilArtinEquiv x = (w : TopologicalAbelianization WeilGroupReal)) :
    toGalois w = Complex.conjAe ↔ (x : ℝ) < 0 := by
  rw [toGalois_eq_conjAe_iff, ← topologicalAbelianizationEquiv_mk, ← h,
    topologicalAbelianizationEquiv_localWeilArtinEquiv, Units.val_inv_eq_inv_val, inv_neg_iff]

end TauCeti.ClassFieldTheory.WeilGroupReal
