/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Projective
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# The determinant of the adelic unitary groups as a norm-one idele

Let `E` be a CM field, `U` the ideles of `E` of norm one to the maximal real subfield, and
`G_f = U(1_n)(𝔸_f)` the finite adelic unitary group. The determinant of `g ∈ G_f` is a finite
idele `a` with `a · conj(a) = 1`, so the idele with infinite components `1` and finite part `det g`
is a point of `U`.

More generally, for a sign vector `s`, the determinant of `g ∈ G(s)` has infinite component
`det g_∞` and finite component `det g_f`, both of norm one, so it is a point of `U` that depends
continuously on `g`.

In rank one, `G_f = U(1)(𝔸_f)` is commutative, and the finite part `u ↦ u_f` of a norm-one idele,
as a `1 × 1` matrix, is a continuous homomorphism `U → G_f` that is a left inverse of the
determinant.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.detNormOne`: the determinant `G_f → U`, `g ↦ (1, det g)`.
* `TauCeti.finiteAdelicUnitaryGroup.ofNormOne`: the finite part `U → U(1)(𝔸_f)`, `u ↦ u_f`.
* `TauCeti.finiteAdelicUnitaryGroup.detNormOneIdele`: `detNormOne` with values in `normOneIdeles`.
* `TauCeti.adelicUnitaryGroup.det`: the determinant `G(s) → U`, `g ↦ (det g_∞, det g_f)`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.valued_det_proj_conjPlace_mul_valued_det_proj_eq_one`:
  `|det g_{conj w}| |det g_w| = 1` for `g ∈ G_f` and a finite place `w`.
* `TauCeti.adelicUnitaryGroup.coe_det`: `det g` is the product of the ideles `(det g_∞, 1)` and
  `(1, det g_f)`.
* `TauCeti.adelicUnitaryGroup.coe_det_ofFinite`, `TauCeti.adelicUnitaryGroup.coe_det_ofInfinite`:
  on `G_f` the determinant is `detNormOne`, and on `G_∞(s)` it is `det g_∞` at the infinite places.
* `TauCeti.adelicUnitaryGroup.det_ofFinite`: on `G_f` the determinant is `detNormOneIdele`.
* `TauCeti.adelicUnitaryGroup.exists_det_ofFinite_eq_ideleDivConj`: Hilbert 90 for `det (1, k)`.
* `TauCeti.finiteAdelicUnitaryGroup.det_mul_mem_integralUnits`: if `g k` is integral, for `g ∈ G_f`
  and `k ∈ GL_n(Ô)`, then `det (g k)` is an integral unit.
* `TauCeti.adelicUnitaryGroup.continuous_det`: the determinant of `G(s)` is continuous.
* `TauCeti.adelicUnitaryGroup.det_negEquiv`: `g ↦ g⁻ ∈ G(-s)` keeps the determinant.

## Attribution

`TauCeti.adelicUnitaryGroup.det` and `TauCeti.adelicUnitaryGroup.continuous_det` are ported from
`New.G.det` in `src/Lib/Weil/DualPair/Defs.lean` and `New.G.continuous_det` in
`src/Lib/Weil/DualPair/WeilAction.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
`TauCeti.adelicUnitaryGroup.exists_det_ofFinite_eq_ideleDivConj` is the Hilbert 90 step of
`New.AutChar.HasWeight.norm_apply_detFin_eq_one` in
`src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of the same repository and commit.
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

variable (E) in
/-- The determinant `g ↦ (1, det g)` of `G_f`, as a map to `normOneIdeles`: `detNormOne`
composed with the inclusion of the kernel of the norm into `normOneIdeles`, which is equal to it
but not definitionally so outside its defining module. -/
def detNormOneIdele : finiteAdelicUnitaryGroup E ι →* normOneIdeles (maximalRealSubfield E) E :=
  (((ideleNormMap (maximalRealSubfield E) E).toMonoidHom.ker.subtype).comp
    (detNormOne E ι)).codRestrict _ fun g ↦
      mem_normOneIdeles_iff.2 (MonoidHom.mem_ker.1 (detNormOne E ι g).property)

/-- The underlying idele of `detNormOneIdele E g` is that of `detNormOne E ι g`. -/
@[simp]
theorem coe_detNormOneIdele (g : finiteAdelicUnitaryGroup E ι) :
    (detNormOneIdele E g : IdeleGroup (𝓞 E) E) = detNormOne E ι g :=
  (rfl)

/-- **Unitarity and valuations.** For `g ∈ G_f`, the valuations of the determinants of the
components at `conj w` and at `w` are inverse to each other. -/
theorem valued_det_proj_conjPlace_mul_valued_det_proj_eq_one (w : HeightOneSpectrum (𝓞 E))
    (g : finiteAdelicUnitaryGroup E ι) :
    Valued.v (GeneralLinearGroup.det (proj E ι w.conjPlace g) : w.conjPlace.adicCompletion E) *
      Valued.v (GeneralLinearGroup.det (proj E ι w g) : w.adicCompletion E) = 1 := by
  have h : star (GeneralLinearGroup.det (g : GL ι 𝔸ᶠ[E]) : 𝔸ᶠ[E]) *
      (GeneralLinearGroup.det (g : GL ι 𝔸ᶠ[E]) : 𝔸ᶠ[E]) = 1 := by
    rw [GeneralLinearGroup.val_det_apply]
    exact Unitary.star_mul_self_of_mem
      (det_of_mem_unitary (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 g.property))
  rw [val_det_proj, val_det_proj, ← FiniteAdeleRing.valued_star_apply, ← map_mul,
    ← FiniteAdeleRing.mul_apply, h, FiniteAdeleRing.one_apply, map_one]

open FiniteAdeleRing in
/-- If `g k` is integral, for `g` unitary and `k ∈ GL_ι(Ô)`, then `det (g k)` is an integral
unit. -/
theorem det_mul_mem_integralUnits (g : finiteAdelicUnitaryGroup E ι)
    {k : GL ι (FiniteAdeleRing (𝓞 E) E)}
    (hk : k ∈ (FiniteAdeleRing.integralGL E ι (R := 𝓞 E)).range)
    (hX : ∀ i j, (((g : GL ι (FiniteAdeleRing (𝓞 E) E)) * k : GL ι (FiniteAdeleRing (𝓞 E) E)) :
      Matrix ι ι (FiniteAdeleRing (𝓞 E) E)) i j ∈ integralAdeles (𝓞 E) E) :
    GeneralLinearGroup.det ((g : GL ι (FiniteAdeleRing (𝓞 E) E)) * k) ∈
      integralUnits (𝓞 E) E := by
  have hg : g ∈ integralAdelicUnitaryGroup E ι := mem_integralAdelicUnitaryGroup_iff.2 <|
    (FiniteAdeleRing.forall_mul_mem_integralAdeles_iff hk).1
      (by simpa only [Units.val_mul] using hX)
  obtain ⟨k', rfl⟩ := hk
  rw [map_mul, FiniteAdeleRing.integralGL_def]
  exact mul_mem (integralAdelicUnitaryGroup.det_mem_integralUnits ⟨g, hg⟩)
    (FiniteAdeleRing.det_map_mem_integralUnits k')

section RankOne

/-- The finite adelic unitary group of rank one is commutative. -/
instance : IsMulCommutative (finiteAdelicUnitaryGroup E Unit) :=
  ⟨⟨fun g h ↦ Subtype.ext <| by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, GeneralLinearGroup.eq_scalar_det (g : GL Unit 𝔸ᶠ[E])]
    exact GeneralLinearGroup.scalar_commute _ _⟩⟩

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

/-- The finite part of the determinant of a point of `U(1)(𝔸_f)` is the point itself. -/
@[simp]
theorem ofNormOne_detNormOneIdele (g : finiteAdelicUnitaryGroup E Unit) :
    ofNormOne E (detNormOneIdele E g) = g := by
  refine Subtype.ext ?_
  rw [coe_ofNormOne, coe_detNormOneIdele, coe_detNormOne, IdeleGroup.toFiniteIdele_ofFiniteIdele]
  exact (GeneralLinearGroup.eq_scalar_det _).symm

/-- The finite part `u ↦ u_f` of a norm-one idele is continuous. -/
theorem continuous_ofNormOne : Continuous (ofNormOne E) := by
  have hf : Continuous fun x : normOneIdeles (maximalRealSubfield E) E ↦
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val :=
    (IdeleGroup.continuous_toFiniteIdele (𝓞 E) E).comp continuous_subtypeVal
  exact Continuous.subtype_mk (GeneralLinearGroup.continuous_scalar.comp hf) _

end RankOne

end TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.adelicUnitaryGroup

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] (s : n → ℤˣ)

/-- The **determinant** `G(s) → U(1)(𝔸)`: the norm-one idele with infinite component `det g_∞` and
finite component `det g_f`. The finite factor is `detNormOne` of the finite component. -/
def det : adelicUnitaryGroup E s →* normOneIdeles (maximalRealSubfield E) E :=
  ((IdeleGroup.ofInfiniteIdele (𝓞 E) E).comp
      (GeneralLinearGroup.det.comp ((MonoidHom.fst _ _).comp (adelicUnitaryGroup E s).subtype)) *
    (ideleNormMap (maximalRealSubfield E) E).toMonoidHom.ker.subtype.comp
      ((finiteAdelicUnitaryGroup.detNormOne E n).comp (finitePart E s))).codRestrict _ fun g ↦
    mul_mem (ofInfiniteIdele_mem_ker_ideleNormMap (Units.ext
        (Unitary.mem_iff_self_mul_star.1 (det_mem_unitary_of_mem_unitaryGroupOf
          (isUnit_diagonal_intCast_units s) g.property.1))))
      (finiteAdelicUnitaryGroup.detNormOne E n (finitePart E s g)).property

variable {E s}

/-- The underlying idele of `det g` is the product of the idele with infinite component `det g_∞`
and finite components `1` and the idele with infinite components `1` and finite part `det g_f`. -/
theorem coe_det (g : adelicUnitaryGroup E s) :
    (det E s g : IdeleGroup (𝓞 E) E) =
      IdeleGroup.ofInfiniteIdele (𝓞 E) E
          (GeneralLinearGroup.det (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E
          (GeneralLinearGroup.det (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2) := by
  -- The finite factor is `detNormOne` of the finite component; unfolding `det` then leaves the
  -- product of its two factors.
  rw [← coe_finitePart, ← finiteAdelicUnitaryGroup.coe_detNormOne]
  simp [det]

/-- `g ↦ g⁻` keeps the determinant. -/
@[simp]
theorem det_negEquiv (g : adelicUnitaryGroup E s) : det E (-s) (negEquiv E s g) = det E s g :=
  Subtype.ext (by rw [coe_det, coe_det, coe_negEquiv])

/-- The infinite component of `det g` is `det g_∞`. -/
@[simp]
theorem units_map_fst_det (g : adelicUnitaryGroup E s) :
    Units.map (MonoidHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E]) (det E s g : IdeleGroup (𝓞 E) E) =
      GeneralLinearGroup.det (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 := by
  ext1
  simp [coe_det]

/-- The finite component of `det g` is `det g_f`. -/
@[simp]
theorem toFiniteIdele_det (g : adelicUnitaryGroup E s) :
    IdeleGroup.toFiniteIdele (𝓞 E) E (det E s g : IdeleGroup (𝓞 E) E) =
      GeneralLinearGroup.det (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 := by
  ext1
  simp [coe_det]

-- Not `@[simp]`: `simp` proves it from `det_ofFinite` and `coe_detNormOneIdele`.
/-- On the finite adelic unitary group `G_f ⊆ G(s)`, the determinant is `detNormOne`:
`det (1, g) = (1, det g)`. -/
theorem coe_det_ofFinite (g : finiteAdelicUnitaryGroup E n) :
    (det E s (ofFinite E s g) : IdeleGroup (𝓞 E) E) =
      finiteAdelicUnitaryGroup.detNormOne E n g := by
  rw [finiteAdelicUnitaryGroup.coe_detNormOne]
  simp [coe_det]

/-- On the finite adelic unitary group `G_f ⊆ G(s)`, the determinant is `detNormOneIdele`, as a
norm-one idele: `det (1, g) = (1, det g)`. -/
@[simp]
theorem det_ofFinite (g : finiteAdelicUnitaryGroup E n) :
    det E s (ofFinite E s g) = finiteAdelicUnitaryGroup.detNormOneIdele E g :=
  Subtype.ext <| by rw [coe_det_ofFinite, finiteAdelicUnitaryGroup.coe_detNormOneIdele]

/-- By Hilbert 90 for finite ideles, the determinant of a finite point `(1, k)` of an adelic
unitary group is `ideleDivConj (ofFiniteIdele y)` for a finite idele `y` with
`y / star y = det k`. -/
theorem exists_det_ofFinite_eq_ideleDivConj (s : n → ℤˣ) (k : finiteAdelicUnitaryGroup E n) :
    ∃ y : (FiniteAdeleRing (𝓞 E) E)ˣ,
      y / star y = Matrix.GeneralLinearGroup.det (k : GL n 𝔸ᶠ[E]) ∧
        det E s (ofFinite E s k) = ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E y) := by
  have hz : Matrix.GeneralLinearGroup.det (k : GL n 𝔸ᶠ[E]) ∈ unitarySubgroup (𝔸ᶠ[E])ˣ := by
    rw [mem_unitarySubgroup_iff, TauCeti.mem_unitary_units_iff,
      Matrix.GeneralLinearGroup.val_det_apply]
    exact Matrix.det_of_mem_unitary (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 k.property)
  obtain ⟨y, hy⟩ := finiteIdeleDivConj_surjective (E := E) ⟨_, hz⟩
  have hy' : y / star y = Matrix.GeneralLinearGroup.det (k : GL n 𝔸ᶠ[E]) := by
    rw [← coe_finiteIdeleDivConj_apply, hy]
  exact ⟨y, hy', Subtype.ext (by
    rw [coe_det_ofFinite, finiteAdelicUnitaryGroup.coe_detNormOne,
      coe_ideleDivConj_ofFiniteIdele, hy'])⟩

/-- On the archimedean unitary group `G_∞(s) ⊆ G(s)`, the determinant of `(g, 1)` is the idele
with infinite component `det g` and finite components `1`. -/
@[simp]
theorem coe_det_ofInfinite (g : infiniteAdelicUnitaryGroup E s) :
    (det E s (ofInfinite E s g) : IdeleGroup (𝓞 E) E) =
      IdeleGroup.ofInfiniteIdele (𝓞 E) E
        (GeneralLinearGroup.det (g : GL n (InfiniteAdeleRing E))) := by
  simp [coe_det]

/-- The determinant `G(s) → U(1)(𝔸)` is continuous. -/
@[fun_prop]
theorem continuous_det : Continuous (det E s) := by
  have hg : Continuous fun g : adelicUnitaryGroup E s ↦
      (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) := continuous_subtypeVal
  exact continuous_induced_rng.2
    ((((IdeleGroup.continuous_ofInfiniteIdele (𝓞 E) E).comp
        (Matrix.GeneralLinearGroup.continuous_det.comp hg.fst)).mul
      ((IdeleGroup.continuous_ofFiniteIdele (𝓞 E) E).comp
        (Matrix.GeneralLinearGroup.continuous_det.comp hg.snd))).congr fun g ↦ (coe_det g).symm)

end TauCeti.adelicUnitaryGroup
