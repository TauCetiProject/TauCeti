/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Projective
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# The determinant of the finite adelic unitary group as a norm-one idele

Let `E` be a CM field, `U` the ideles of `E` of norm one to the maximal real subfield, and
`G_f = U(1_n)(𝔸_f)` the finite adelic unitary group. The determinant of `g ∈ G_f` is a finite
idele `a` with `a · conj(a) = 1`, so the idele with infinite components `1` and finite part `det g`
is a point of `U`.

In rank one, `G_f = U(1)(𝔸_f)` is commutative, and the finite part `u ↦ u_f` of a norm-one idele,
as a `1 × 1` matrix, is a continuous homomorphism `U → G_f` that is a left inverse of the
determinant.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.detNormOne`: the determinant `G_f → U`, `g ↦ (1, det g)`.
* `TauCeti.finiteAdelicUnitaryGroup.ofNormOne`: the finite part `U → U(1)(𝔸_f)`, `u ↦ u_f`.
* `TauCeti.finiteAdelicUnitaryGroup.detNormOneIdele`: `detNormOne` in rank one, with values in
  `normOneIdeles`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] (ι : Type*) [Fintype ι]
  [DecidableEq ι]

/-- The determinant `G_f → U` of the finite adelic unitary group, `g ↦ (1, det g)`: the norm-one
idele with infinite components `1` and finite part `det g`. -/
def detNormOne : finiteAdelicUnitaryGroup E ι →*
    MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E)) :=
  ((IdeleGroup.ofFiniteIdele (𝓞 E) E).comp
      (GeneralLinearGroup.det.comp (finiteAdelicUnitaryGroup E ι).subtype)).codRestrict _
    fun g ↦ ofFiniteIdele_mem_ker_ideleNormMap <| Units.ext <| by
      simpa using Unitary.mul_star_self_of_mem
        (det_of_mem_unitary (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 g.property))

variable {E ι}

/-- The underlying idele of `detNormOne g` has infinite components `1` and finite part `det g`. -/
theorem coe_detNormOne (g : finiteAdelicUnitaryGroup E ι) :
    (detNormOne E ι g : IdeleGroup (𝓞 E) E) =
      IdeleGroup.ofFiniteIdele (𝓞 E) E
        (GeneralLinearGroup.det (g : GL ι (FiniteAdeleRing (𝓞 E) E))) :=
  -- `detNormOne` is a `codRestrict` of this composite.
  (rfl)

section RankOne

/-- The finite adelic unitary group of rank one is commutative. -/
instance : IsMulCommutative (finiteAdelicUnitaryGroup E Unit) :=
  ⟨⟨fun g h ↦ Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ by
    rcases i; rcases j; simp [Matrix.mul_apply, mul_comm]⟩⟩

variable (E) in
/-- The finite part `u ↦ u_f` of a norm-one idele, as a point of `U(1)(𝔸_f)`. -/
def ofNormOne : normOneIdeles (maximalRealSubfield E) E →* finiteAdelicUnitaryGroup E Unit :=
  ((GeneralLinearGroup.scalar Unit).comp
      ((IdeleGroup.toFiniteIdele (𝓞 E) E).comp (normOneIdeles _ E).subtype)).codRestrict _
    fun x ↦ mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 <| by
      simpa [GeneralLinearGroup.coe_scalar] using
        (Matrix.UnitaryGroup.scalarHom Unit 𝔸ᶠ[E]
          ⟨_, toFiniteIdele_mem_unitary_of_mem_normOneIdeles x.property⟩).property

/-- The point `ofNormOne E u` is the scalar matrix of the finite part of `u`. -/
@[simp]
theorem coe_ofNormOne (x : normOneIdeles (maximalRealSubfield E) E) :
    (ofNormOne E x : GL Unit 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar Unit (IdeleGroup.toFiniteIdele (𝓞 E) E x.val) :=
  (rfl)

variable (E) in
/-- The determinant `g ↦ (1, det g)` of `U(1)(𝔸_f)`, as a map to `normOneIdeles`: `detNormOne`
composed with the inclusion of the kernel of the norm into `normOneIdeles`, which is equal to it
but not definitionally so outside its defining module. -/
def detNormOneIdele : finiteAdelicUnitaryGroup E Unit →* normOneIdeles (maximalRealSubfield E) E :=
  (((ideleNormMap (maximalRealSubfield E) E).toMonoidHom.ker.subtype).comp
    (detNormOne E Unit)).codRestrict _ fun g ↦
      mem_normOneIdeles_iff.2 (MonoidHom.mem_ker.1 (detNormOne E Unit g).property)

/-- The underlying idele of `detNormOneIdele E g` is that of `detNormOne E Unit g`. -/
@[simp]
theorem coe_detNormOneIdele (g : finiteAdelicUnitaryGroup E Unit) :
    (detNormOneIdele E g : IdeleGroup (𝓞 E) E) = detNormOne E Unit g :=
  (rfl)

/-- The finite part of the determinant of a point of `U(1)(𝔸_f)` is the point itself. -/
@[simp]
theorem ofNormOne_detNormOneIdele (g : finiteAdelicUnitaryGroup E Unit) :
    ofNormOne E (detNormOneIdele E g) = g := by
  refine Subtype.ext ?_
  rw [coe_ofNormOne, coe_detNormOneIdele, coe_detNormOne, IdeleGroup.toFiniteIdele_ofFiniteIdele]
  refine Units.ext <| Matrix.ext fun i j ↦ ?_
  rcases i; rcases j
  simp [GeneralLinearGroup.coe_scalar, Matrix.det_unique]

/-- The finite part `u ↦ u_f` of a norm-one idele is continuous. -/
theorem continuous_ofNormOne : Continuous (ofNormOne E) := by
  have hf : Continuous fun x : normOneIdeles (maximalRealSubfield E) E ↦
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val :=
    (IdeleGroup.continuous_toFiniteIdele (𝓞 E) E).comp continuous_subtypeVal
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _ <;>
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_ <;> rcases i <;> rcases j
  · simpa [Function.comp_def, GeneralLinearGroup.coe_scalar] using
      Units.continuous_val.comp hf
  · simpa [Function.comp_def, GeneralLinearGroup.coe_scalar, ← map_inv] using
      Units.continuous_coe_inv.comp hf

end RankOne

end TauCeti.finiteAdelicUnitaryGroup
