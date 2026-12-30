/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
public import TauCeti.Topology.Algebra.Group.Units
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

/-!
# The idele norm of a number field

An idele of a number field `K` is a unit `x` of the adele ring `𝔸_K`
(`NumberField.IdeleGroup (𝓞 K) K`).  Its coordinate `x_v` at every place is a unit of the
completion `K_v`, and at all but finitely many finite places it is a unit of the valuation ring.
The **idele norm** is the product of the normalized local absolute values of the coordinates,
```
‖x‖ = ∏_{w | ∞} |x_w|_w · ∏_{v < ∞} ‖x_v‖_v,
```
where `|·|_w` is the absolute value at a real place and its square at a complex place
(`completionNormalizedAbsValue`), and `‖·‖_v` is the norm of the `v`-adic completion, which
sends a uniformizer to `(N v)⁻¹`.  Almost every finite factor is `1`, so the product is a finite
one.  The idele norm is a group homomorphism to the positive reals, and the product formula says
exactly that it is trivial on the principal ideles, which is what lets it descend to the idele
class group.

## Main definitions

* `TauCeti.GlobalNumberFields.ideleNorm`: the idele norm, a homomorphism to `ℝ≥0ˣ`.
* `TauCeti.GlobalNumberFields.ideleNormSection`: the continuous section of the idele norm at an
  infinite place `w`, the idele whose `w`-coordinate is `t ^ (1 / m_w)` and whose other
  coordinates are `1`.

## Main results

* `NumberField.IdeleGroup.mem_of_forall_ofCompletion_mem_of_forall_ofAdicCompletion_mem`: a closed
  subgroup of the idele group contains an idele if it contains the local components of the idele.
* `NumberField.IdeleGroup.ofAdicCompletion_fst`: an idele concentrated at a finite place has
  infinite part `1`.
* `NumberField.IdeleGroup.eq_of_mk_eq_of_fst_eq`: an idele is determined by its class and its
  infinite part.
* `NumberField.IdeleClassGroup.ofAdicCompletion_injective`: the map from the units of a finite
  completion to the idele class group is injective.
* `TauCeti.GlobalNumberFields.eventually_norm_ideleFiniteCoord_eq_one`: the finite coordinates of
  an idele have norm `1` at all but finitely many places.
* `TauCeti.GlobalNumberFields.coe_ideleNorm`: the idele norm is the product of the normalized local
  absolute values of the coordinates.
* `TauCeti.GlobalNumberFields.ideleNorm_unitEmbedding`: the idele norm of a principal idele is `1`;
  this is the product formula `NumberField.prod_abs_eq_one`, read on ideles.
* `TauCeti.GlobalNumberFields.principalSubgroup_le_ker_ideleNorm`: the principal ideles lie in the
  kernel of the idele norm.
* `TauCeti.GlobalNumberFields.coe_ideleNorm_ofAdicCompletion`,
  `TauCeti.GlobalNumberFields.coe_ideleNorm_ofCompletion`: on an idele concentrated at one place
  the idele norm is the normalized absolute value at that place.
* `TauCeti.GlobalNumberFields.coe_ideleNorm_ofAdicCompletion_of_valued_eq_exp_neg_one`: an idele
  concentrated at a finite place `v` with a uniformizer as coordinate has idele norm `N(v)⁻¹`.
* `TauCeti.GlobalNumberFields.continuous_ideleNorm`: the idele norm is continuous, because the
  finite factors are locally constant on the idele group.
* `TauCeti.GlobalNumberFields.ideleNorm_ideleNormSection`: the section is right inverse to the
  idele norm.
* `TauCeti.GlobalNumberFields.ideleNorm_surjective`: every positive real number is an idele norm.
* `TauCeti.GlobalNumberFields.exists_idele_norm_ideleInfiniteCoord_sq_eq`: over a totally
  complex field, an idele with prescribed squared absolute values at the infinite places and
  finite part `1`.
* `TauCeti.GlobalNumberFields.coe_ideleNorm_eq_mixedEmbedding_norm_mul`: the idele norm of `z` is
  `|N_{K ⊗ ℝ/ℝ}(z_∞)| · ∏ᶠ v, ‖z_v‖`, where the infinite part `z_∞` is read in the mixed space.
* `TauCeti.GlobalNumberFields.mixedEmbedding_norm_eq_ideleNorm`: for an idele whose finite part is
  an everywhere-integral unit, its idele norm equals the mixed norm of its infinite part.
* `TauCeti.GlobalNumberFields.coe_ideleNorm_twoInf`: `|2_∞|_𝔸 = 2 ^ [K : ℚ]`, and its integral
  powers `coe_ideleNorm_twoInf_zpow`: `|2_∞ ^ k|_𝔸 = (2 ^ [K : ℚ]) ^ k`.

## References

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §16.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, §3.3.
* `TauCeti.GlobalNumberFields.coe_ideleNorm_eq_mixedEmbedding_norm_mul` is adapted from
  https://github.com/TauCetiProject/TauCeti/pull/47174 by Dharmavati213, a port of
  `New.ZetaIntegral.ideleModule` of https://github.com/leanprover-community/riemann-hypothesis at
  commit `bc0e48a9c6`, file `src/Lib/ClassField/HeckeL/IdelicThetaSum.lean` (Apache 2.0; it
  descends from lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped NNReal

variable {K : Type*} [Field K]

/-! ### Coordinates of an idele -/

section Coordinates

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]

/-- The finite coordinate of a principal idele is the image of the global element. -/
@[simp]
theorem IsDedekindDomain.HeightOneSpectrum.ideleFiniteCoord_unitEmbedding
    (v : HeightOneSpectrum R) (x : Kˣ) :
    v.ideleFiniteCoord (IdeleGroup.unitEmbedding R K x) =
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x :=
  Units.ext <| by
    rw [HeightOneSpectrum.coe_ideleFiniteCoord]
    rfl

/-- The distance from one of the coordinate at `v` of a principal idele is measured by the
`v`-adic valuation of `x - 1`. -/
theorem IsDedekindDomain.HeightOneSpectrum.valued_ideleFiniteCoord_unitEmbedding_sub_one
    (v : HeightOneSpectrum R) (x : Kˣ) :
    Valued.v ((v.ideleFiniteCoord (IdeleGroup.unitEmbedding R K x) :
        v.adicCompletion K) - 1) = v.valuation K ((x : K) - 1) := by
  rw [HeightOneSpectrum.ideleFiniteCoord_unitEmbedding, Units.coe_map]
  simp only [MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe]
  rw [← map_one (algebraMap K (v.adicCompletion K)), ← map_sub]
  simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    Algebra.algebraMap_self_apply, valuedAdicCompletion_eq_valuation']

/-- The infinite coordinate of a principal idele is the image of the global element. -/
@[simp]
theorem NumberField.InfinitePlace.ideleInfiniteCoord_unitEmbedding
    (w : InfinitePlace K) (x : Kˣ) :
    w.ideleInfiniteCoord (IdeleGroup.unitEmbedding R K x) =
      Units.map (algebraMap K w.Completion).toMonoidHom x :=
  Units.ext <| by
    rw [InfinitePlace.coe_ideleInfiniteCoord]
    rfl

/-- At its own place, the finite coordinate of an idele concentrated at a finite place `v` is the
given unit of `K_v`. -/
@[simp]
theorem IsDedekindDomain.HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self
    (v : HeightOneSpectrum R)
    (u : (v.adicCompletion K)ˣ) :
    v.ideleFiniteCoord (IdeleGroup.ofAdicCompletion R K v u) = u :=
  Units.ext <| by
    rw [HeightOneSpectrum.coe_ideleFiniteCoord]
    exact FiniteAdeleRing.ofAdicCompletion_apply_self K v u

/-- Away from its own place, the finite coordinates of an idele concentrated at a finite place are
trivial. -/
@[simp]
theorem IsDedekindDomain.HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne
    (v' : HeightOneSpectrum R) {v : HeightOneSpectrum R} (h : v' ≠ v)
    (u : (v.adicCompletion K)ˣ) :
    v'.ideleFiniteCoord (IdeleGroup.ofAdicCompletion R K v u) = 1 :=
  Units.ext <| by
    rw [HeightOneSpectrum.coe_ideleFiniteCoord]
    exact FiniteAdeleRing.ofAdicCompletion_apply_of_ne K h u

/-- The infinite part of an idele concentrated at a finite place is `1`. -/
@[simp]
theorem NumberField.IdeleGroup.ofAdicCompletion_fst (v : HeightOneSpectrum R)
    (u : (v.adicCompletion K)ˣ) :
    ((IdeleGroup.ofAdicCompletion R K v u : IdeleGroup R K) : AdeleRing R K).1 = 1 :=
  -- This is the definition of `AdeleRing.ofAdicCompletion`.
  (rfl)

/-- An idele is determined by its class and its infinite part, because a principal idele that is `1`
at the infinite places is `1`. -/
theorem NumberField.IdeleGroup.eq_of_mk_eq_of_fst_eq [NumberField K] {a b : IdeleGroup R K}
    (h : (a : IdeleClassGroup R K) = b) (h' : (a : AdeleRing R K).1 = (b : AdeleRing R K).1) :
    a = b := by
  obtain ⟨x, hx⟩ := (QuotientGroup.eq_iff_div_mem).1 h
  have hab : IdeleGroup.unitEmbedding R K x * b = a := by rw [hx, div_mul_cancel]
  -- The infinite part of `b` is a unit, so that of the principal idele `x` is `1`.
  have hb : IsUnit (b : AdeleRing R K).1 := b.isUnit.map (RingHom.fst _ _)
  obtain rfl : x = 1 := Units.ext ((algebraMap K (InfiniteAdeleRing K)).injective
    ((hb.mul_eq_right.1 ((congrArg (fun a : IdeleGroup R K ↦ (a : AdeleRing R K).1) hab).trans
      h')).trans (map_one _).symm))
  rw [← hab, map_one, one_mul]

/-- **`K_vˣ` embeds in the idele class group**: a unit of `K_v` is determined by the class of the
idele concentrated at `v` with that component. -/
theorem NumberField.IdeleClassGroup.ofAdicCompletion_injective [NumberField K]
    (v : HeightOneSpectrum R) : Function.Injective (IdeleClassGroup.ofAdicCompletion R K v) := by
  intro u u' h
  simp only [IdeleClassGroup.ofAdicCompletion_apply] at h
  have h' := IdeleGroup.eq_of_mk_eq_of_fst_eq h (by simp only [IdeleGroup.ofAdicCompletion_fst])
  rw [← v.ideleFiniteCoord_ofAdicCompletion_self u, h', v.ideleFiniteCoord_ofAdicCompletion_self]

/-- The finite coordinates of a product of ideles, one concentrated at each place of a finite set
`S` of finite places: the prescribed unit at a place of `S`, and `1` elsewhere. -/
theorem IsDedekindDomain.HeightOneSpectrum.ideleFiniteCoord_prod_ofAdicCompletion
    [DecidableEq (HeightOneSpectrum R)] (v' : HeightOneSpectrum R)
    (S : Finset (HeightOneSpectrum R)) (u : ∀ v : HeightOneSpectrum R, (v.adicCompletion K)ˣ) :
    v'.ideleFiniteCoord (∏ v ∈ S, IdeleGroup.ofAdicCompletion R K v (u v)) =
      if v' ∈ S then u v' else 1 := by
  rw [map_prod]
  split_ifs with hv'
  · rw [Finset.prod_eq_single_of_mem v' hv' fun v _ hv ↦
      v'.ideleFiniteCoord_ofAdicCompletion_of_ne (Ne.symm hv) (u v)]
    exact v'.ideleFiniteCoord_ofAdicCompletion_self (u v')
  · exact Finset.prod_eq_one fun v hv ↦
      v'.ideleFiniteCoord_ofAdicCompletion_of_ne (ne_of_mem_of_not_mem hv hv').symm (u v)

/-- The infinite coordinates of an idele concentrated at a finite place are trivial. -/
@[simp]
theorem NumberField.InfinitePlace.ideleInfiniteCoord_ofAdicCompletion
    (w : InfinitePlace K) (v : HeightOneSpectrum R)
    (u : (v.adicCompletion K)ˣ) :
    w.ideleInfiniteCoord (IdeleGroup.ofAdicCompletion R K v u) = 1 :=
  Units.ext <| by
    rw [InfinitePlace.coe_ideleInfiniteCoord]
    rfl

/-- At its own place, the infinite coordinate of an idele concentrated at an infinite place `w`
is the given unit of `K_w`. -/
@[simp]
theorem NumberField.InfinitePlace.ideleInfiniteCoord_ofCompletion_self
    (w : InfinitePlace K) (u : w.Completionˣ) :
    w.ideleInfiniteCoord (IdeleGroup.ofCompletion R K w u) = u :=
  Units.ext <| by
    classical
    rw [InfinitePlace.coe_ideleInfiniteCoord]
    exact (InfiniteAdeleRing.ofCompletion_apply w u w).trans (Pi.mulSingle_eq_same _ _)

/-- Away from its own place, the infinite coordinates of an idele concentrated at an infinite
place are trivial. -/
@[simp]
theorem NumberField.InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne
    (w' : InfinitePlace K) {w : InfinitePlace K} (h : w' ≠ w)
    (u : w.Completionˣ) :
    w'.ideleInfiniteCoord (IdeleGroup.ofCompletion R K w u) = 1 :=
  Units.ext <| by
    classical
    rw [InfinitePlace.coe_ideleInfiniteCoord]
    exact (InfiniteAdeleRing.ofCompletion_apply w u w').trans
      (Pi.mulSingle_eq_of_ne h _)

/-- The infinite coordinates of an idele with trivial infinite components are trivial. -/
@[simp]
theorem NumberField.InfinitePlace.ideleInfiniteCoord_ofFiniteIdele
    (w : InfinitePlace K) (a : (FiniteAdeleRing R K)ˣ) :
    w.ideleInfiniteCoord (IdeleGroup.ofFiniteIdele R K a) = 1 :=
  Units.ext <| by
    rw [coe_ideleInfiniteCoord, IdeleGroup.coe_ofFiniteIdele]
    rfl

/-- The finite coordinate of an idele built from a finite idele is its original coordinate. -/
@[simp]
theorem IsDedekindDomain.HeightOneSpectrum.ideleFiniteCoord_ofFiniteIdele
    (v : HeightOneSpectrum R) (a : (FiniteAdeleRing R K)ˣ) :
    v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele R K a) = FiniteAdeleRing.unitsProj K v a :=
  Units.ext <| by
    rw [coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele, FiniteAdeleRing.coe_unitsProj_apply]

/-- The finite coordinate of the idele built from the principal finite idele of `x ∈ Kˣ` is the
image of `x` in the completion. -/
theorem IsDedekindDomain.HeightOneSpectrum.ideleFiniteCoord_ofFiniteIdele_unitEmbedding
    (v : HeightOneSpectrum R) (x : Kˣ) :
    v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele R K (FiniteAdeleRing.unitEmbedding R K x)) =
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x := by
  rw [← HeightOneSpectrum.ideleFiniteCoord_unitEmbedding v x]
  refine Units.ext ?_
  simp only [HeightOneSpectrum.coe_ideleFiniteCoord, ← IdeleGroup.coe_toFiniteIdele,
    IdeleGroup.toFiniteIdele_ofFiniteIdele, IdeleGroup.toFiniteIdele_unitEmbedding]

/-- The finite coordinates of an idele concentrated at an infinite place are trivial. -/
@[simp]
theorem IsDedekindDomain.HeightOneSpectrum.ideleFiniteCoord_ofCompletion
    (v : HeightOneSpectrum R) (w : InfinitePlace K)
    (u : w.Completionˣ) :
    v.ideleFiniteCoord (IdeleGroup.ofCompletion R K w u) = 1 :=
  Units.ext <| by
    rw [HeightOneSpectrum.coe_ideleFiniteCoord]
    rfl

/-- The infinite coordinates of a product of ideles, one concentrated at each place of a finite set
`T` of infinite places: the prescribed unit at a place of `T`, and `1` elsewhere. -/
theorem NumberField.InfinitePlace.ideleInfiniteCoord_prod_ofCompletion
    [DecidableEq (InfinitePlace K)] (w' : InfinitePlace K)
    (T : Finset (InfinitePlace K)) (u : ∀ w : InfinitePlace K, w.Completionˣ) :
    w'.ideleInfiniteCoord (∏ w ∈ T, IdeleGroup.ofCompletion R K w (u w)) =
      if w' ∈ T then u w' else 1 := by
  rw [map_prod]
  split_ifs with hw'
  · rw [Finset.prod_eq_single_of_mem w' hw' fun w _ hw ↦
      w'.ideleInfiniteCoord_ofCompletion_of_ne hw.symm (u w)]
    exact w'.ideleInfiniteCoord_ofCompletion_self (u w')
  · exact Finset.prod_eq_one fun w hw ↦
      w'.ideleInfiniteCoord_ofCompletion_of_ne (ne_of_mem_of_not_mem hw hw').symm (u w)

/-- **Splitting an idele coordinatewise**: for a finite set `S` of finite places and a finite set
`T` of infinite places, an idele `x` is a product `z * y` where `y` has the coordinates of `x` at
the places in `S` and `T` and is trivial elsewhere, while `z` is trivial at those places and has
the coordinates of `x` elsewhere. -/
theorem NumberField.IdeleGroup.exists_mul_eq_coord_ite
    [DecidableEq (HeightOneSpectrum R)] [DecidableEq (InfinitePlace K)] (x : IdeleGroup R K)
    (S : Finset (HeightOneSpectrum R)) (T : Finset (InfinitePlace K)) :
    ∃ y z : IdeleGroup R K, z * y = x ∧
      (∀ v, v.ideleFiniteCoord y = if v ∈ S then v.ideleFiniteCoord x else 1) ∧
      (∀ v, v.ideleFiniteCoord z = if v ∈ S then 1 else v.ideleFiniteCoord x) ∧
      (∀ w, w.ideleInfiniteCoord y = if w ∈ T then w.ideleInfiniteCoord x else 1) ∧
      (∀ w, w.ideleInfiniteCoord z = if w ∈ T then 1 else w.ideleInfiniteCoord x) := by
  set y : IdeleGroup R K :=
    (∏ v ∈ S, IdeleGroup.ofAdicCompletion R K v (v.ideleFiniteCoord x)) *
      ∏ w ∈ T, IdeleGroup.ofCompletion R K w (w.ideleInfiniteCoord x) with hy
  have hyf (v : HeightOneSpectrum R) :
      v.ideleFiniteCoord y = if v ∈ S then v.ideleFiniteCoord x else 1 := by
    rw [hy, map_mul, v.ideleFiniteCoord_prod_ofAdicCompletion, map_prod]
    simp [HeightOneSpectrum.ideleFiniteCoord_ofCompletion]
  have hyi (w : InfinitePlace K) :
      w.ideleInfiniteCoord y = if w ∈ T then w.ideleInfiniteCoord x else 1 := by
    rw [hy, map_mul, w.ideleInfiniteCoord_prod_ofCompletion, map_prod]
    simp
  refine ⟨y, y⁻¹ * x, (mul_comm _ _).trans (mul_inv_cancel_left y x), hyf, fun v ↦ ?_, hyi,
    fun w ↦ ?_⟩
  · rw [map_mul, map_inv, hyf]
    split_ifs <;> simp
  · rw [map_mul, map_inv, hyi]
    split_ifs <;> simp

/-- **An idele is the product of its archimedean components and its finite component**: the
ideles concentrated at the infinite places, carrying the infinite coordinates of `x`, times the
idele with the finite component of `x` and trivial infinite components. -/
theorem NumberField.IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele [NumberField K]
    (x : IdeleGroup R K) :
    (∏ w, IdeleGroup.ofCompletion R K w (w.ideleInfiniteCoord x)) *
      IdeleGroup.ofFiniteIdele R K (IdeleGroup.toFiniteIdele R K x) = x := by
  classical
  refine IdeleGroup.ext (fun w ↦ ?_) (fun v ↦ ?_)
  · rw [map_mul, map_prod, InfinitePlace.ideleInfiniteCoord_ofFiniteIdele, mul_one,
      Finset.prod_eq_single w
        (fun w' _ hw' ↦ InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne w hw'.symm _)
        (fun h ↦ (h (Finset.mem_univ _)).elim),
      InfinitePlace.ideleInfiniteCoord_ofCompletion_self]
  · simp only [map_mul, map_prod, HeightOneSpectrum.ideleFiniteCoord_ofCompletion,
      Finset.prod_const_one, one_mul]
    apply Units.ext
    simp only [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele,
      IdeleGroup.coe_toFiniteIdele]

/-- The idele concentrated at a finite place `v` is the finite idele concentrated at `v`,
extended by `1` at the infinite places. -/
theorem IsDedekindDomain.HeightOneSpectrum.ofAdicCompletion_eq_ofFiniteIdele
    (v : HeightOneSpectrum R) (u : (v.adicCompletion K)ˣ) :
    IdeleGroup.ofAdicCompletion R K v u =
      IdeleGroup.ofFiniteIdele R K (FiniteAdeleRing.unitsOfAdicCompletion K v u) :=
  Units.ext (by
    rw [IdeleGroup.val_ofAdicCompletion_apply, IdeleGroup.coe_ofFiniteIdele,
      FiniteAdeleRing.coe_unitsOfAdicCompletion_apply])

/-- A closed subgroup of the idele group contains an idele if it contains the local components of
that idele, each extended by `1` at the other places. -/
theorem NumberField.IdeleGroup.mem_of_forall_ofCompletion_mem_of_forall_ofAdicCompletion_mem
    [NumberField K] {U : Subgroup (IdeleGroup R K)} (hU : IsClosed (U : Set (IdeleGroup R K)))
    {x : IdeleGroup R K}
    (hinf : ∀ w : InfinitePlace K, IdeleGroup.ofCompletion R K w (w.ideleInfiniteCoord x) ∈ U)
    (hfin : ∀ v : HeightOneSpectrum R,
      IdeleGroup.ofAdicCompletion R K v (v.ideleFiniteCoord x) ∈ U) :
    x ∈ U := by
  classical
  rw [← IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele x]
  refine U.mul_mem (U.prod_mem fun w _ ↦ hinf w) ?_
  refine Subgroup.mem_comap.1 <|
    FiniteAdeleRing.mem_of_forall_unitsOfAdicCompletion_unitsProj_mem
      (U := U.comap (IdeleGroup.ofFiniteIdele R K)) (x := IdeleGroup.toFiniteIdele R K x)
      (hU.preimage (IdeleGroup.continuous_ofFiniteIdele R K)) fun v ↦ ?_
  have h : FiniteAdeleRing.unitsProj K v (IdeleGroup.toFiniteIdele R K x) = v.ideleFiniteCoord x :=
    Units.ext (by
      rw [FiniteAdeleRing.coe_unitsProj_apply, IdeleGroup.coe_toFiniteIdele,
        HeightOneSpectrum.coe_ideleFiniteCoord])
  rw [h]
  exact Subgroup.mem_comap.2
    ((congrArg (· ∈ U) (v.ofAdicCompletion_eq_ofFiniteIdele _)).mp (hfin v))

end Coordinates

namespace TauCeti.GlobalNumberFields

variable [NumberField K]

/-- The finite coordinates of an idele are units of the valuation ring, that is, have norm `1`,
at all but finitely many places. -/
theorem eventually_norm_ideleFiniteCoord_eq_one (x : IdeleGroup (𝓞 K) K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      ‖(v.ideleFiniteCoord x : v.adicCompletion K)‖ = 1 := by
  have hx : IsUnit (x : AdeleRing (𝓞 K) K).2 :=
    x.isUnit.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))
  filter_upwards [(FiniteAdeleRing.isUnit_iff.mp hx).2] with v hv
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, FinitePlace.norm_def, hv]
  simp

/-- The norms of the finite coordinates of an idele have finite multiplicative support. -/
theorem hasFiniteMulSupport_norm_ideleFiniteCoord (x : IdeleGroup (𝓞 K) K) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      ‖(v.ideleFiniteCoord x : v.adicCompletion K)‖ :=
  Filter.eventually_cofinite.mp (eventually_norm_ideleFiniteCoord_eq_one x)

/-! ### The idele norm -/

/-- The product of the normalized local absolute values of the coordinates of an idele, as a real
number; `coe_ideleNorm` states this formula for the bundled `ideleNorm`. -/
private def ideleNormAux (x : IdeleGroup (𝓞 K) K) : ℝ :=
  (∏ w, completionNormalizedAbsValue w (w.ideleInfiniteCoord x)) *
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(v.ideleFiniteCoord x : v.adicCompletion K)‖

private lemma ideleNormAux_nonneg (x : IdeleGroup (𝓞 K) K) : 0 ≤ ideleNormAux x :=
  mul_nonneg (Finset.prod_nonneg fun w _ ↦ by simp [completionNormalizedAbsValue_apply])
    (finprod_nonneg fun _ ↦ norm_nonneg _)

private lemma ideleNormAux_mul (x y : IdeleGroup (𝓞 K) K) :
    ideleNormAux (x * y) = ideleNormAux x * ideleNormAux y := by
  simp only [ideleNormAux, map_mul, Units.val_mul, norm_mul, Finset.prod_mul_distrib]
  rw [finprod_mul_distrib (hasFiniteMulSupport_norm_ideleFiniteCoord x)
    (hasFiniteMulSupport_norm_ideleFiniteCoord y)]
  ring

/-- **The idele norm** of a number field: the product over all places of the normalized local
absolute values of the coordinates of an idele, a positive real number.  At a real place the local
factor is the absolute value, at a complex place its square, and at a finite place the norm of the
`v`-adic completion, which is `1` at almost every place. -/
def ideleNorm : IdeleGroup (𝓞 K) K →* ℝ≥0ˣ :=
  MonoidHom.toHomUnits
    { toFun x := (ideleNormAux x).toNNReal
      map_one' := by simp [ideleNormAux]
      map_mul' x y := by rw [ideleNormAux_mul, Real.toNNReal_mul (ideleNormAux_nonneg x)] }

/-- The idele norm is the product of the normalized local absolute values of the coordinates. -/
theorem coe_ideleNorm (x : IdeleGroup (𝓞 K) K) :
    ((ideleNorm x : ℝ≥0) : ℝ) =
      (∏ w, completionNormalizedAbsValue w (w.ideleInfiniteCoord x)) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(v.ideleFiniteCoord x : v.adicCompletion K)‖ :=
  Real.coe_toNNReal _ (ideleNormAux_nonneg x)

/-- With infinite component `1`, the idele norm equals the norm of the underlying finite adele. -/
theorem coe_ideleNorm_ofFiniteIdele (y : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ((ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 K) K y) : ℝ≥0) : ℝ) =
      ‖(y : FiniteAdeleRing (𝓞 K) K)‖ := by
  rw [coe_ideleNorm, FiniteAdeleRing.norm_eq_finprod_of_unit]
  simp only [InfinitePlace.ideleInfiniteCoord_ofFiniteIdele, Units.val_one, map_one,
    Finset.prod_const_one, one_mul, HeightOneSpectrum.ideleFiniteCoord_ofFiniteIdele,
    FiniteAdeleRing.coe_unitsProj_apply]

/-- With finite component `1`, the idele norm is the product of the normalized absolute values of
the infinite coordinates. -/
theorem coe_ideleNorm_ofInfiniteIdele (a : (InfiniteAdeleRing K)ˣ) :
    ((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 K) K a) : ℝ≥0) : ℝ) =
      ∏ w, completionNormalizedAbsValue w ((a : InfiniteAdeleRing K) w) := by
  have h (v : HeightOneSpectrum (𝓞 K)) :
      ‖(v.ideleFiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 K) K a) : v.adicCompletion K)‖ = 1 := by
    simp
  rw [coe_ideleNorm]
  simp only [h, finprod_one, mul_one]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  simp

/-- For a totally complex field, the idele norm of an idele with infinite part `a` and finite part
`1` is `∏_w ‖a_w‖²`. -/
theorem coe_ideleNorm_ofInfiniteIdele_of_isTotallyComplex [IsTotallyComplex K]
    (a : (InfiniteAdeleRing K)ˣ) :
    ((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 K) K a) : ℝ≥0) : ℝ) =
      ∏ w, ‖(a : InfiniteAdeleRing K) w‖ ^ 2 := by
  rw [coe_ideleNorm_ofInfiniteIdele]
  exact Finset.prod_congr rfl fun w _ ↦
    w.completionNormalizedAbsValue_of_isComplex (IsTotallyComplex.isComplex w) _

/-- The finite idele norm of an everywhere-integral unit is one. -/
@[simp]
theorem ideleNorm_ofFiniteIdele_eq_one_of_mem_integralUnits {y : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hy : y ∈ FiniteAdeleRing.integralUnits (𝓞 K) K) :
    ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 K) K y) = 1 := by
  apply Units.ext
  apply NNReal.coe_injective
  rw [coe_ideleNorm_ofFiniteIdele, FiniteAdeleRing.norm_eq_finprod_of_unit]
  have hv (v : HeightOneSpectrum (𝓞 K)) : ‖(y : FiniteAdeleRing (𝓞 K) K) v‖ = 1 :=
    Valued.toNormedField.norm_eq_one_iff.mpr (FiniteAdeleRing.mem_integralUnits_iff.mp hy v)
  simp only [hv, finprod_one, Units.val_one, NNReal.coe_one]

/-- The idele norm is the mixed norm `|N_{K ⊗ ℝ/ℝ}(z_∞)|` of the infinite part, read in the mixed
space, times the product of the norms of the finite coordinates. -/
theorem coe_ideleNorm_eq_mixedEmbedding_norm_mul (z : IdeleGroup (𝓞 K) K) :
    ((ideleNorm z : ℝ≥0) : ℝ) =
      mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace K (z : AdeleRing (𝓞 K) K).1) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(v.ideleFiniteCoord z : v.adicCompletion K)‖ := by
  rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
    InfiniteAdeleRing.mixedEmbedding_norm_ringEquiv_mixedSpace,
    InfiniteAdeleRing.norm_def]
  simp only [coe_ideleNorm, completionNormalizedAbsValue_apply,
    InfinitePlace.coe_ideleInfiniteCoord]

/-- For an idele whose finite part is an everywhere-integral unit, the idele norm is the mixed norm
of its infinite part. -/
theorem mixedEmbedding_norm_eq_ideleNorm {z : IdeleGroup (𝓞 K) K}
    (hz : IdeleGroup.toFiniteIdele (𝓞 K) K z ∈ FiniteAdeleRing.integralUnits (𝓞 K) K) :
    mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace K (z : AdeleRing (𝓞 K) K).1) =
      ((ideleNorm z : NNReal) : ℝ) := by
  have hfin (v : HeightOneSpectrum (𝓞 K)) :
      ‖(v.ideleFiniteCoord z : v.adicCompletion K)‖ = 1 := by
    have hv := FiniteAdeleRing.mem_integralUnits_iff.mp hz v
    rw [IdeleGroup.coe_toFiniteIdele] at hv
    rw [HeightOneSpectrum.coe_ideleFiniteCoord, FinitePlace.norm_def, hv, map_one, NNReal.coe_one]
  rw [coe_ideleNorm_eq_mixedEmbedding_norm_mul, finprod_congr hfin, finprod_one, mul_one]

/-- The idele `2_∞` has idele norm `|2_∞|_𝔸 = 2 ^ [K : ℚ]`. -/
theorem coe_ideleNorm_twoInf :
    ((ideleNorm (twoInf K) : ℝ≥0) : ℝ) = (2 : ℝ) ^ Module.finrank ℚ K := by
  have h2 : Algebra.norm ℚ (2 : K) = 2 ^ Module.finrank ℚ K := by
    simpa using Algebra.norm_natCast (S := K) ℚ 2
  -- the finite part of `2_∞` is `1`, so its idele norm is the mixed norm of `2 : K`,
  -- which is `|N_{K/ℚ}(2)|`
  rw [← mixedEmbedding_norm_eq_ideleNorm (by rw [toFiniteIdele_twoInf]; exact one_mem _),
    ← zpow_one (twoInf K), coe_twoInf_zpow, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  simp [mixedEmbedding.norm_eq_norm, h2]

/-- The integral powers of `2_∞` have idele norm `|2_∞ ^ k|_𝔸 = (2 ^ [K : ℚ]) ^ k`. -/
theorem coe_ideleNorm_twoInf_zpow (k : ℤ) :
    ((ideleNorm (twoInf K ^ k) : ℝ≥0) : ℝ) = ((2 : ℝ) ^ Module.finrank ℚ K) ^ k := by
  simp only [map_zpow, Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, coe_ideleNorm_twoInf]

/-- **The product formula on ideles**: the idele norm of a principal idele is `1`. -/
@[simp]
theorem ideleNorm_unitEmbedding (x : Kˣ) : ideleNorm (IdeleGroup.unitEmbedding (𝓞 K) K x) = 1 := by
  have hfin (v : HeightOneSpectrum (𝓞 K)) :
      ‖(v.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 K) K x) : v.adicCompletion K)‖ =
        normalizedAbsValue (Sum.inl v) (x : K) := by
    rw [normalizedAbsValue_inl, ← FinitePlace.norm_embedding]
    simp only [HeightOneSpectrum.ideleFiniteCoord_unitEmbedding, Units.coe_map,
      RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass]
    rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      FinitePlace.embedding_apply]
    simp
  ext
  rw [coe_ideleNorm, finprod_congr hfin, finprod_normalizedAbsValue_inl x.ne_zero]
  simp only [InfinitePlace.ideleInfiniteCoord_unitEmbedding, Units.coe_map,
    RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, completionNormalizedAbsValue_algebraMap,
    InfinitePlace.prod_eq_abs_norm]
  have h0 : |Algebra.norm ℚ (x : K)| ≠ 0 := by simp [Algebra.norm_eq_zero_iff]
  push_cast
  rw [mul_inv_cancel₀ (by exact_mod_cast h0)]

/-- The idele norm is trivial on the principal ideles. -/
theorem principalSubgroup_le_ker_ideleNorm :
    IdeleGroup.principalSubgroup (𝓞 K) K ≤ (ideleNorm (K := K)).ker := by
  rintro _ ⟨x, rfl⟩
  exact ideleNorm_unitEmbedding x

/-- Left multiplication by a principal idele preserves the idele norm. -/
@[simp]
theorem ideleNorm_principal_mul (γ : IdeleGroup.principalSubgroup (𝓞 K) K)
    (b : IdeleGroup (𝓞 K) K) :
    ideleNorm ((γ : IdeleGroup (𝓞 K) K) * b) = ideleNorm b := by
  rw [map_mul, MonoidHom.mem_ker.mp (principalSubgroup_le_ker_ideleNorm γ.property), one_mul]

/-- The real-valued idele norm is strictly positive. -/
theorem coe_ideleNorm_pos (b : IdeleGroup (𝓞 K) K) : 0 < ((ideleNorm b : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (ideleNorm b).ne_zero)

/-- On an idele concentrated at one finite place `v`, the idele norm is the norm of the `v`-adic
coordinate. -/
@[simp]
theorem coe_ideleNorm_ofAdicCompletion (v : HeightOneSpectrum (𝓞 K))
    (u : (v.adicCompletion K)ˣ) :
    ((ideleNorm (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) : ℝ≥0) : ℝ) =
      ‖(u : v.adicCompletion K)‖ := by
  rw [coe_ideleNorm, finprod_eq_single _ v fun v' hv' ↦ by
    simp [v'.ideleFiniteCoord_ofAdicCompletion_of_ne hv']]
  simp

/-- An idele concentrated at one finite place `v`, with a uniformizer of `K_v` as `v`-adic
coordinate, has idele norm `N(v)⁻¹`. -/
theorem coe_ideleNorm_ofAdicCompletion_of_valued_eq_exp_neg_one (v : HeightOneSpectrum (𝓞 K))
    {u : (v.adicCompletion K)ˣ} (hu : Valued.v (u : v.adicCompletion K) = WithZero.exp (-1)) :
    ((ideleNorm (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) : ℝ≥0) : ℝ) =
      (v.asIdeal.absNorm : ℝ)⁻¹ := by
  rw [coe_ideleNorm_ofAdicCompletion, FinitePlace.norm_adicCompletion_eq_absNorm_zpow v u.ne_zero,
    hu, WithZero.log_exp, zpow_neg_one]

/-- On an idele concentrated at one infinite place `w`, the idele norm is the normalized absolute
value of the `w`-coordinate. -/
@[simp]
theorem coe_ideleNorm_ofCompletion (w : InfinitePlace K) (u : w.Completionˣ) :
    ((ideleNorm (IdeleGroup.ofCompletion (𝓞 K) K w u) : ℝ≥0) : ℝ) =
      completionNormalizedAbsValue w u := by
  rw [coe_ideleNorm, Finset.prod_eq_single w (fun w' _ hw' ↦ by
    simp [w'.ideleInfiniteCoord_ofCompletion_of_ne hw']) (by simp)]
  simp

/-! ### The section at one infinite place -/

variable (K) in
/-- The continuous section of the idele norm at the infinite place `w`: the idele whose
`w`-coordinate is the positive real number `t ^ (1 / m_w)` and whose other coordinates are `1`. -/
def ideleNormSection (w : InfinitePlace K) : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K where
  toMonoidHom := (IdeleGroup.ofCompletion (𝓞 K) K w).comp (completionNormSection w)
  continuous_toFun :=
    (IdeleGroup.continuous_ofCompletion (𝓞 K) K w).comp (completionNormSection w).continuous

/-- The section of the idele norm at `w` is concentrated at `w`, with coordinate
`completionNormSection w t`. -/
theorem ideleNormSection_apply (w : InfinitePlace K) (t : ℝ≥0ˣ) :
    ideleNormSection K w t = IdeleGroup.ofCompletion (𝓞 K) K w (completionNormSection w t) :=
  (rfl)

/-- **The section is right inverse to the idele norm.** -/
@[simp]
theorem ideleNorm_ideleNormSection (w : InfinitePlace K) (t : ℝ≥0ˣ) :
    ideleNorm (ideleNormSection K w t) = t :=
  Units.ext <| NNReal.eq <| by
    rw [ideleNormSection_apply, coe_ideleNorm_ofCompletion,
      completionNormalizedAbsValue_completionNormSection]

open scoped NumberField.AdeleRing in
/-- For positive reals `t w` indexed by the infinite places of a totally complex field there is
an idele with squared absolute value `t w` at each infinite place `w`, finite part `1` and idele
norm `∏ w, t w`. -/
theorem exists_idele_norm_ideleInfiniteCoord_sq_eq
    [IsTotallyComplex K] {t : InfinitePlace K → ℝ} (ht : ∀ w, 0 < t w) :
    ∃ δ : IdeleGroup (𝓞 K) K,
      (∀ w, ‖(w.ideleInfiniteCoord δ : w.Completion)‖ ^ 2 = t w) ∧ (δ : 𝔸[K]).2 = 1 ∧
      ((ideleNorm δ : ℝ≥0) : ℝ) = ∏ w, t w := by
  classical
  let u (w : InfinitePlace K) : ℝ≥0ˣ := Units.mk0 (t w).toNNReal (Real.toNNReal_pos.2 (ht w)).ne'
  have hu (w : InfinitePlace K) : ((u w : ℝ≥0) : ℝ) = t w := by
    rw [Units.val_mk0, Real.coe_toNNReal _ (ht w).le]
  refine ⟨∏ w, ideleNormSection K w (u w), fun w ↦ ?_, ?_, ?_⟩
  · simp only [ideleNormSection_apply]
    rw [InfinitePlace.ideleInfiniteCoord_prod_ofCompletion (R := 𝓞 K) w Finset.univ]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [← IsTotallyComplex.mult_eq w, ← InfinitePlace.completionNormalizedAbsValue_apply,
      InfinitePlace.completionNormalizedAbsValue_completionNormSection, hu]
  · rw [← IdeleGroup.coe_toFiniteIdele]
    simp [ideleNormSection_apply, IdeleGroup.toFiniteIdele_ofCompletion]
  · simp only [map_prod, ideleNorm_ideleNormSection, Units.coe_prod, NNReal.coe_prod, hu]

/-! ### Continuity and surjectivity -/

/-- An idele whose finite coordinates, and those of its inverse, are all integral has finite
coordinates of norm `1`. -/
private lemma norm_ideleFiniteCoord_eq_one_of_mem_integralAdeles {u : IdeleGroup (𝓞 K) K}
    (hu : (u : AdeleRing (𝓞 K) K).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K)
    (hu' : ((u⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).2 ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K)
    (v : HeightOneSpectrum (𝓞 K)) :
    ‖(v.ideleFiniteCoord u : v.adicCompletion K)‖ = 1 := by
  have h₁ : ‖(v.ideleFiniteCoord u : v.adicCompletion K)‖ ≤ 1 :=
    Valued.toNormedField.norm_le_one_iff.mpr <| by
      simpa only [HeightOneSpectrum.coe_ideleFiniteCoord,
        HeightOneSpectrum.mem_adicCompletionIntegers] using
        FiniteAdeleRing.mem_integralAdeles.mp hu v
  have h₂ : ‖(v.ideleFiniteCoord u⁻¹ : v.adicCompletion K)‖ ≤ 1 :=
    Valued.toNormedField.norm_le_one_iff.mpr <| by
      simpa only [HeightOneSpectrum.coe_ideleFiniteCoord,
        HeightOneSpectrum.mem_adicCompletionIntegers] using
        FiniteAdeleRing.mem_integralAdeles.mp hu' v
  have h : ‖(v.ideleFiniteCoord u : v.adicCompletion K)‖ *
      ‖(v.ideleFiniteCoord u⁻¹ : v.adicCompletion K)‖ = 1 := by
    rw [← norm_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, norm_one]
  nlinarith [norm_nonneg (v.ideleFiniteCoord u : v.adicCompletion K),
    norm_nonneg (v.ideleFiniteCoord u⁻¹ : v.adicCompletion K)]

/-- The idele norm is locally the product of the infinite factors, up to a constant: the ideles
whose finite coordinates are units of the valuation rings form an open neighbourhood of `1` on
which every finite factor is `1`. -/
private lemma continuous_ideleNormAux : Continuous (ideleNormAux (K := K)) := by
  let W : Set (AdeleRing (𝓞 K) K) := {a | a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}
  have hW : IsOpen W := (FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).preimage continuous_snd
  let U : Set (IdeleGroup (𝓞 K) K) := {u | (u : AdeleRing (𝓞 K) K) ∈ W ∧
    ((u⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) ∈ W}
  have hU : IsOpen U :=
    (hW.preimage Units.continuous_val).inter (hW.preimage Units.continuous_coe_inv)
  have hinf : Continuous fun x : IdeleGroup (𝓞 K) K ↦
      ∏ w, completionNormalizedAbsValue w (w.ideleInfiniteCoord x) :=
    continuous_finsetProd _ fun w _ ↦ by
      simp only [InfinitePlace.coe_ideleInfiniteCoord]
      exact (continuous_completionNormalizedAbsValue w).comp
        (((continuous_apply w).comp continuous_fst).comp Units.continuous_val)
  have hU_eq (u : IdeleGroup (𝓞 K) K) (hu : u ∈ U) :
      ideleNormAux u = ∏ w, completionNormalizedAbsValue w (w.ideleInfiniteCoord u) := by
    rw [ideleNormAux, finprod_congr (norm_ideleFiniteCoord_eq_one_of_mem_integralAdeles hu.1 hu.2),
      finprod_one, mul_one]
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hmul : Continuous fun y : IdeleGroup (𝓞 K) K ↦ x⁻¹ * y := continuous_const.mul continuous_id
  have hx : ∀ᶠ y in nhds x, x⁻¹ * y ∈ U :=
    hmul.continuousAt.preimage_mem_nhds <|
      hU.mem_nhds <| by
        rw [inv_mul_cancel]
        exact ⟨(FiniteAdeleRing.integralAdeles (𝓞 K) K).one_mem, by
          rw [inv_one]
          exact (FiniteAdeleRing.integralAdeles (𝓞 K) K).one_mem⟩
  refine (((continuous_const (y := ideleNormAux x)).mul (hinf.comp hmul)).continuousAt
    (x := x)).congr ?_
  filter_upwards [hx] with y hy
  rw [Pi.mul_apply, Function.comp_apply, ← hU_eq _ hy, ← ideleNormAux_mul, mul_inv_cancel_left]

/-- The idele norm is continuous. -/
theorem continuous_ideleNorm : Continuous (ideleNorm (K := K)) :=
  (MonoidHom.continuous_iff_continuous_val _).2 <|
    continuous_real_toNNReal.comp continuous_ideleNormAux

/-- The real-valued idele norm `b ↦ ((ideleNorm b : ℝ≥0) : ℝ)` is continuous. -/
theorem continuous_coe_ideleNorm :
    Continuous (fun b : IdeleGroup (𝓞 K) K ↦ ((ideleNorm b : ℝ≥0) : ℝ)) :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp continuous_ideleNorm)

/-- The idele norm is surjective: every positive real number is the idele norm of an idele
concentrated at a single infinite place. -/
theorem ideleNorm_surjective : Function.Surjective (ideleNorm (K := K)) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact Function.RightInverse.surjective (ideleNorm_ideleNormSection w)

end TauCeti.GlobalNumberFields
