/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.FiniteAdele
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.GaloisAction
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.Algebra.Algebra.Equiv

/-!
# Galois action on ideles, idele classes and `S`-ideles

Let `L/K` be an extension of number fields. The automorphism group `Aut(L/K)` acts on the adeles
of `L` by ring automorphisms (`TauCeti.GlobalNumberFields.adeleGaloisAction`), hence on the ideles
`I_L`, and this action fixes the principal ideles setwise, so it descends to the idele class group
`C_L = I_L / Lˣ`. Both actions are recorded in the scope `AdeleGaloisAction`, beside the action on
the adeles, so that they do not compete with other actions on these groups. A field isomorphism
`e : L ≃+* M` transports idele classes, `C_L ≃* C_M` (`ideleClassEquiv`), and for a
`K`-isomorphism this transport carries the action of `Aut(L/K)` to that of `Aut(M/K)` along
conjugation by `e` (`ideleClassEquiv_smul`).

These actions are continuous. Transport of idele classes along a field isomorphism is a
homeomorphism, since it is induced by the continuous transport of adeles, and the action of
`σ ∈ Aut(L/K)` on `C_L` is the transport along `σ` itself. With the discrete topology on
`Aut(L/K)`, the actions on `I_L` and `C_L` are jointly continuous.

For a set `S` of finite places of `K`, the **`S`-ideles** `I_{L,S}` are the ideles of `L` that are
units at every finite place of `L` not above `S`. They form a subgroup stable under `Aut(L/K)`
(`smul_mem_sIdeles`), and the principal ideles in it are exactly those of the `S`-units of `L`
(`unitEmbedding_mem_sIdeles_iff`), the units of `L` at every finite place not above `S`. When the
classes of the primes above `S` generate the ideal class group of `L`, every idele class is the
class of an `S`-idele (`exists_mem_sIdeles_mk_eq`), so that

```text
C_L = I_{L,S} / U_{L,S}.
```

This is the form in which the cohomology of the idele classes of a cyclic extension is computed
from that of the `S`-ideles and the `S`-units.

## Main definitions

* `TauCeti.GlobalNumberFields.ideleMulDistribMulAction`: the action of `Aut(L/K)` on `I_L`.
* `TauCeti.GlobalNumberFields.ideleClassMulDistribMulAction`: the action of `Aut(L/K)` on `C_L`.
* `TauCeti.GlobalNumberFields.ideleClassEquiv e`: the transport `C_L ≃* C_M` along a field
  isomorphism `e : L ≃+* M`.
* `TauCeti.GlobalNumberFields.sIdeles L S`: the `S`-ideles of `L`.

## Main results

* `TauCeti.GlobalNumberFields.smul_unitEmbedding`: the action on principal ideles is the action
  on `Lˣ`.
* `TauCeti.GlobalNumberFields.ideleClassEquiv_smul`: transport of idele classes along a
  `K`-isomorphism is Galois equivariant.
* `TauCeti.GlobalNumberFields.isHomeomorph_ideleClassEquiv`: transport of idele classes along a
  field isomorphism is a homeomorphism.
* `TauCeti.GlobalNumberFields.continuous_idele_smul` and
  `TauCeti.GlobalNumberFields.continuous_ideleClass_smul`: the Galois actions on ideles and idele
  classes are continuous.
* `TauCeti.GlobalNumberFields.smul_mem_sIdeles`: the `S`-ideles are stable under `Aut(L/K)`.
* `TauCeti.GlobalNumberFields.unitEmbedding_mem_sIdeles_iff`: a principal idele is an `S`-idele
  exactly when it comes from an `S`-unit.
* `TauCeti.GlobalNumberFields.exists_mem_sIdeles_mk_eq`: every idele class is the class of an
  `S`-idele, when the primes above `S` generate the class group.

## References

* J. S. Milne, *Class Field Theory*, Chapter VII, §4.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §§1–2.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped AdeleGaloisAction Pointwise TensorProduct

namespace TauCeti.GlobalNumberFields

variable (K L : Type*) [Field K] [Field L] [NumberField L] [Algebra K L]

/-! ### The Galois action on ideles and idele classes -/

/-- **The Galois action on ideles**: `σ ∈ Aut(L/K)` acts on the units of the adele ring of `L` by
the ring automorphism `TauCeti.GlobalNumberFields.adeleGaloisAction K L σ`. It is a definition
rather than a global instance, available as an instance in the scope `AdeleGaloisAction`. -/
abbrev ideleMulDistribMulAction : MulDistribMulAction (L ≃ₐ[K] L) (IdeleGroup (𝓞 L) L) :=
  Units.mulDistribMulActionRight

scoped[AdeleGaloisAction] attribute [instance]
  TauCeti.GlobalNumberFields.ideleMulDistribMulAction

variable {K L}

/-- The Galois action on an idele is the Galois action on the underlying adele. -/
theorem coe_idele_smul (σ : L ≃ₐ[K] L) (x : IdeleGroup (𝓞 L) L) :
    ((σ • x : IdeleGroup (𝓞 L) L) : AdeleRing (𝓞 L) L) = adeleGaloisAction K L σ x := by
  rw [Units.coe_smul, adele_smul_def]

/-- The Galois action on an idele is `Units.map` of the Galois action on adeles, the form in which
it is written elsewhere. -/
theorem idele_smul_def (σ : L ≃ₐ[K] L) (x : IdeleGroup (𝓞 L) L) :
    σ • x = Units.map (adeleGaloisAction K L σ) x :=
  Units.ext (coe_idele_smul σ x)

/-- The finite part of `σ • x` is the image of the finite part of `x` under the Galois action on
finite adeles. -/
theorem toFiniteIdele_smul (σ : L ≃ₐ[K] L) (x : IdeleGroup (𝓞 L) L) :
    IdeleGroup.toFiniteIdele (𝓞 L) L (σ • x) =
      Units.map (finiteAdeleGaloisAction K L σ : _ →* _) (IdeleGroup.toFiniteIdele (𝓞 L) L x) :=
  Units.ext <| by
    rw [IdeleGroup.coe_toFiniteIdele, coe_idele_smul, adeleGaloisAction_snd, Units.coe_map,
      MonoidHom.coe_ofClass, IdeleGroup.coe_toFiniteIdele]

/-- The infinite part of `σ • x` is the image of the infinite part of `x` under the Galois action
on infinite adeles. -/
theorem units_map_fst_idele_smul (σ : L ≃ₐ[K] L) (x : IdeleGroup (𝓞 L) L) :
    Units.map (MonoidHom.fst (InfiniteAdeleRing L) (FiniteAdeleRing (𝓞 L) L)) (σ • x) =
      Units.map (infiniteAdeleGaloisAction K L σ : _ →* _)
        (Units.map (MonoidHom.fst (InfiniteAdeleRing L) (FiniteAdeleRing (𝓞 L) L)) x) :=
  -- both sides have underlying infinite adele the infinite component of `adeleGaloisAction σ x`
  Units.ext <| (congrArg Prod.fst (coe_idele_smul σ x)).trans (adeleGaloisAction_fst K L σ _)

/-- The idele with finite part `σ a` and infinite part `1` is `σ` applied to the idele with
finite part `a` and infinite part `1`. -/
theorem ofFiniteIdele_map_finiteAdeleGaloisAction (σ : L ≃ₐ[K] L)
    (a : (FiniteAdeleRing (𝓞 L) L)ˣ) :
    IdeleGroup.ofFiniteIdele (𝓞 L) L (Units.map (finiteAdeleGaloisAction K L σ : _ →* _) a) =
      σ • IdeleGroup.ofFiniteIdele (𝓞 L) L a := by
  refine Units.ext ?_
  rw [coe_idele_smul]
  refine Prod.ext ?_ ?_
  · rw [adeleGaloisAction_fst, IdeleGroup.coe_ofFiniteIdele, IdeleGroup.coe_ofFiniteIdele]
    exact (map_one _).symm
  · rw [adeleGaloisAction_snd, IdeleGroup.coe_ofFiniteIdele, IdeleGroup.coe_ofFiniteIdele,
      Units.coe_map, MonoidHom.coe_ofClass]

/-- **The Galois action on principal ideles** is the Galois action on `Lˣ`. -/
@[simp]
theorem smul_unitEmbedding (σ : L ≃ₐ[K] L) (a : Lˣ) :
    σ • IdeleGroup.unitEmbedding (𝓞 L) L a = IdeleGroup.unitEmbedding (𝓞 L) L (σ • a) := by
  refine Units.ext ?_
  rw [coe_idele_smul]
  simp [AlgEquiv.smul_units_def]

/-- The Galois action preserves the principal ideles. -/
theorem smul_mem_principalSubgroup (σ : L ≃ₐ[K] L) {x : IdeleGroup (𝓞 L) L}
    (hx : x ∈ IdeleGroup.principalSubgroup (𝓞 L) L) :
    σ • x ∈ IdeleGroup.principalSubgroup (𝓞 L) L := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨σ • a, (smul_unitEmbedding σ a).symm⟩

variable (K L) in
/-- **The Galois action on idele classes**, induced by the Galois action on ideles, which
preserves the principal ideles. It is a definition rather than a global instance, available as an
instance in the scope `AdeleGaloisAction`. -/
abbrev ideleClassMulDistribMulAction :
    MulDistribMulAction (L ≃ₐ[K] L) (IdeleClassGroup (𝓞 L) L) where
  smul σ := QuotientGroup.map (IdeleGroup.principalSubgroup (𝓞 L) L)
    (IdeleGroup.principalSubgroup (𝓞 L) L)
    (MulDistribMulAction.toMonoidHom (IdeleGroup (𝓞 L) L) σ)
    fun _ hx ↦ Subgroup.mem_comap.2 (smul_mem_principalSubgroup σ hx)
  one_smul c := by
    induction c using QuotientGroup.induction_on with
    | H x => exact congrArg QuotientGroup.mk (one_smul _ x)
  mul_smul σ τ c := by
    induction c using QuotientGroup.induction_on with
    | H x => exact congrArg QuotientGroup.mk (mul_smul σ τ x)
  smul_mul σ c d := map_mul _ c d
  smul_one σ := map_one _

scoped[AdeleGaloisAction] attribute [instance]
  TauCeti.GlobalNumberFields.ideleClassMulDistribMulAction

/-- The Galois action on the class of an idele is the class of the Galois action on the idele. -/
@[simp]
theorem ideleClass_smul_mk (σ : L ≃ₐ[K] L) (x : IdeleGroup (𝓞 L) L) :
    σ • (x : IdeleClassGroup (𝓞 L) L) = ((σ • x : IdeleGroup (𝓞 L) L) : IdeleClassGroup (𝓞 L) L) :=
  (rfl)

/-- The Galois action of `σ ^ i` on bundled finite ideles equals the `i`-th iterate of the action
of `σ`. -/
theorem units_map_finiteAdeleGaloisAction_pow (σ : L ≃ₐ[K] L) (i : ℕ)
    (z : (FiniteAdeleRing (𝓞 L) L)ˣ) :
    Units.map (finiteAdeleGaloisAction K L (σ ^ i) :
        FiniteAdeleRing (𝓞 L) L →* FiniteAdeleRing (𝓞 L) L) z =
      (Units.map (finiteAdeleGaloisAction K L σ :
        FiniteAdeleRing (𝓞 L) L →* FiniteAdeleRing (𝓞 L) L))^[i] z := by
  apply Units.ext
  have hsc : Function.Semiconj Units.val
      (Units.map (finiteAdeleGaloisAction K L σ :
        FiniteAdeleRing (𝓞 L) L →* FiniteAdeleRing (𝓞 L) L))
      (finiteAdeleGaloisAction K L σ) :=
    fun u ↦ by simp only [Units.coe_map, MonoidHom.coe_ofClass]
  rw [Units.coe_map, MonoidHom.coe_ofClass, map_pow, RingAut.coe_pow, ← hsc.iterate_right i]

/-- The twisted norm product of a finite idele over `Finset.range (orderOf σ)` equals `1` in the
finite idele group iff the corresponding product equals `1` in the finite adele ring. -/
theorem prod_range_units_map_finiteAdeleGaloisAction_eq_one_iff (σ : L ≃ₐ[K] L)
    (x : (FiniteAdeleRing (𝓞 L) L)ˣ) :
    ∏ i ∈ Finset.range (orderOf σ),
        Units.map (finiteAdeleGaloisAction K L (σ ^ i) :
          FiniteAdeleRing (𝓞 L) L →* FiniteAdeleRing (𝓞 L) L) x = 1 ↔
      ∏ i ∈ Finset.range (orderOf σ.toRingEquiv),
        finiteAdeleEquiv L L (σ.toRingEquiv ^ i) (x : FiniteAdeleRing (𝓞 L) L) = 1 := by
  rw [Units.ext_iff, Units.coe_prod, Units.val_one]
  simp only [Units.coe_map, MonoidHom.coe_ofClass, finiteAdeleGaloisAction_apply,
    AlgEquiv.toRingEquiv_pow, AlgEquiv.orderOf_toRingEquiv]

/-! ### Transport of idele classes along field isomorphisms -/

section Transport

variable {M : Type*} [Field M] [NumberField M]

/-- Transport of ideles along a field isomorphism `e : L ≃+* M` maps the principal ideles of `L`
onto those of `M`. -/
theorem map_principalSubgroup_adeleEquiv (e : L ≃+* M) :
    (IdeleGroup.principalSubgroup (𝓞 L) L).map
        (Units.mapEquiv (adeleEquiv L M e).toMulEquiv : IdeleGroup (𝓞 L) L →* IdeleGroup (𝓞 M) M) =
      IdeleGroup.principalSubgroup (𝓞 M) M := by
  ext x
  simp only [Subgroup.mem_map, MonoidHom.mem_range]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨Units.map (e : L →* M) a, Units.ext (by simp)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨_, ⟨Units.map (e.symm : M →* L) b, rfl⟩, Units.ext (by simp)⟩

/-- **Transport of idele classes along a field isomorphism**: an isomorphism `e : L ≃+* M` of
number fields induces `C_L ≃* C_M`, sending the class of an idele `a` of `L` to the class of its
transport `adeleEquiv L M e a` (`ideleClassEquiv_mk`). -/
def ideleClassEquiv (e : L ≃+* M) : IdeleClassGroup (𝓞 L) L ≃* IdeleClassGroup (𝓞 M) M :=
  QuotientGroup.congr _ _ (Units.mapEquiv (adeleEquiv L M e).toMulEquiv)
    (map_principalSubgroup_adeleEquiv e)

/-- `ideleClassEquiv e` sends the class of an idele `a` to the class of its transport along
`adeleEquiv L M e`. -/
@[simp]
theorem ideleClassEquiv_mk (e : L ≃+* M) (a : IdeleGroup (𝓞 L) L) :
    ideleClassEquiv e (a : IdeleClassGroup (𝓞 L) L) =
      ((Units.map (adeleEquiv L M e).toMonoidHom a : IdeleGroup (𝓞 M) M) :
        IdeleClassGroup (𝓞 M) M) :=
  (rfl)

/-- The inverse of the transport of idele classes along `e` is the transport along `e.symm`. -/
@[simp]
theorem ideleClassEquiv_symm (e : L ≃+* M) : (ideleClassEquiv e).symm = ideleClassEquiv e.symm := by
  ext c
  induction c using QuotientGroup.induction_on with
  | H a =>
    rw [MulEquiv.symm_apply_eq, ideleClassEquiv_mk, ideleClassEquiv_mk]
    refine congrArg _ (Units.ext ?_)
    rw [Units.coe_map, Units.coe_map, ← adeleEquiv_symm]
    exact ((adeleEquiv L M e).apply_symm_apply a).symm

/-- Transport of idele classes along the identity field isomorphism is the identity. -/
@[simp]
theorem ideleClassEquiv_refl : ideleClassEquiv (RingEquiv.refl L) = MulEquiv.refl _ := by
  ext c
  induction c using QuotientGroup.induction_on with
  | H a =>
    rw [ideleClassEquiv_mk, adeleEquiv_refl]
    rfl

/-- Transport of idele classes respects composition of field isomorphisms. -/
@[simp]
theorem ideleClassEquiv_trans {N : Type*} [Field N] [NumberField N] (e : L ≃+* M)
    (f : M ≃+* N) :
    (ideleClassEquiv e).trans (ideleClassEquiv f) = ideleClassEquiv (e.trans f) := by
  ext c
  induction c using QuotientGroup.induction_on with
  | H a =>
    rw [MulEquiv.trans_apply, ideleClassEquiv_mk, ideleClassEquiv_mk, ideleClassEquiv_mk]
    exact congrArg _ (Units.ext (RingEquiv.congr_fun (adeleEquiv_trans L M N e f) a))

variable [Algebra K M]

/-- **Transport of idele classes is Galois equivariant**: along a `K`-isomorphism `e : L ≃ₐ[K] M`,
the action of `σ ∈ Aut(L/K)` on `C_L` corresponds to the action of its conjugate
`e σ e⁻¹ ∈ Aut(M/K)` (`AlgEquiv.autCongr`) on `C_M`. -/
theorem ideleClassEquiv_smul (e : L ≃ₐ[K] M) (σ : L ≃ₐ[K] L) (c : IdeleClassGroup (𝓞 L) L) :
    ideleClassEquiv (e : L ≃+* M) (σ • c) = e.autCongr σ • ideleClassEquiv (e : L ≃+* M) c := by
  induction c using QuotientGroup.induction_on with
  | H a =>
    rw [ideleClass_smul_mk, ideleClassEquiv_mk, ideleClassEquiv_mk, ideleClass_smul_mk]
    refine congrArg _ (Units.ext ?_)
    -- Both sides are the transport of `a` along `σ` followed by `e`.
    have h : σ.toRingEquiv.trans (e : L ≃+* M) =
        (e : L ≃+* M).trans (e.autCongr σ).toRingEquiv := by
      ext x
      simp
    simp only [Units.coe_map, coe_idele_smul, adeleGaloisAction_apply]
    exact (RingEquiv.congr_fun (adeleEquiv_trans L L M σ.toRingEquiv e) a).trans
      ((congrArg (adeleEquiv L M · (a : AdeleRing (𝓞 L) L)) h).trans
        (RingEquiv.congr_fun (adeleEquiv_trans L M M e (e.autCongr σ).toRingEquiv) a).symm)

end Transport

/-! ### Continuity -/

section Continuity

variable {M : Type*} [Field M] [NumberField M]

/-- **Transport of idele classes along a field isomorphism is continuous.** It is induced by the
transport of ideles, which is continuous for the units topology because the transport of adeles
`adeleEquiv L M e` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ideleClassEquiv (e : L ≃+* M) : Continuous (ideleClassEquiv e) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr <|
    (QuotientGroup.continuous_mk.comp <|
      Continuous.units_map (adeleEquiv L M e).toMonoidHom (continuous_adeleEquiv L M e)).congr
        fun a ↦ (ideleClassEquiv_mk e a).symm

/-- **Transport of idele classes along a field isomorphism is a homeomorphism**: its inverse is
the transport along `e.symm`, which is continuous as well. -/
theorem isHomeomorph_ideleClassEquiv (e : L ≃+* M) : IsHomeomorph (ideleClassEquiv e) :=
  isHomeomorph_iff_exists_inverse.mpr ⟨continuous_ideleClassEquiv e, ideleClassEquiv e.symm,
    fun c ↦ by rw [← ideleClassEquiv_symm, MulEquiv.symm_apply_apply],
    fun c ↦ by rw [← ideleClassEquiv_symm, MulEquiv.apply_symm_apply],
    continuous_ideleClassEquiv e.symm⟩

/-- The Galois action of `σ ∈ Aut(L/K)` on idele classes is the transport of idele classes along
the field automorphism `σ`. -/
theorem ideleClass_smul_eq_ideleClassEquiv (σ : L ≃ₐ[K] L) (c : IdeleClassGroup (𝓞 L) L) :
    σ • c = ideleClassEquiv σ.toRingEquiv c := by
  induction c using QuotientGroup.induction_on with
  | H x =>
    rw [ideleClass_smul_mk, ideleClassEquiv_mk]
    refine congrArg _ (Units.ext ?_)
    rw [coe_idele_smul, adeleGaloisAction_apply, Units.coe_map]
    -- `RingEquiv.toMonoidHom` is an abbreviation, so its coercion is that of the ring equivalence
    rfl

/-- **The Galois action on ideles is continuous**: each `σ ∈ Aut(L/K)` acts on the ideles by
`Units.map` of the continuous ring automorphism `adeleGaloisAction K L σ` of the adeles, which is
continuous for the units topology. -/
@[continuity, fun_prop]
theorem continuous_idele_smul (σ : L ≃ₐ[K] L) :
    Continuous fun x : IdeleGroup (𝓞 L) L ↦ σ • x :=
  (Continuous.units_map (adeleGaloisAction K L σ).toMonoidHom
    (continuous_adeleGaloisAction K L σ)).congr fun x ↦ (idele_smul_def σ x).symm

/-- **The Galois action on idele classes is continuous**, being the transport of idele classes
along a field automorphism. -/
@[continuity, fun_prop]
theorem continuous_ideleClass_smul (σ : L ≃ₐ[K] L) :
    Continuous fun c : IdeleClassGroup (𝓞 L) L ↦ σ • c :=
  (continuous_ideleClassEquiv σ.toRingEquiv).congr fun c ↦
    (ideleClass_smul_eq_ideleClassEquiv σ c).symm

/-- Each `σ ∈ Aut(L/K)` acts continuously on the ideles. -/
instance : ContinuousConstSMul (L ≃ₐ[K] L) (IdeleGroup (𝓞 L) L) :=
  ⟨continuous_idele_smul⟩

/-- Each `σ ∈ Aut(L/K)` acts continuously on the idele classes. -/
instance : ContinuousConstSMul (L ≃ₐ[K] L) (IdeleClassGroup (𝓞 L) L) :=
  ⟨continuous_ideleClass_smul⟩

/-- With the discrete topology on field automorphisms, the Galois action on ideles is jointly
continuous. -/
instance [TopologicalSpace (L ≃ₐ[K] L)] [DiscreteTopology (L ≃ₐ[K] L)] :
    ContinuousSMul (L ≃ₐ[K] L) (IdeleGroup (𝓞 L) L) :=
  ⟨continuous_prod_of_discrete_left.mpr continuous_idele_smul⟩

/-- With the discrete topology on field automorphisms, the Galois action on idele classes is
jointly continuous. -/
instance [TopologicalSpace (L ≃ₐ[K] L)] [DiscreteTopology (L ≃ₐ[K] L)] :
    ContinuousSMul (L ≃ₐ[K] L) (IdeleClassGroup (𝓞 L) L) :=
  ⟨continuous_prod_of_discrete_left.mpr continuous_ideleClass_smul⟩

end Continuity

/-! ### `S`-ideles -/

variable (S : Set (HeightOneSpectrum (𝓞 K)))

variable (L) in
/-- **The `S`-ideles.** For a set `S` of finite places of `K`, the ideles of `L` whose component
at every finite place of `L` not above `S` is a unit of the ring of integers of the completion.
Every infinite component is unconstrained. -/
def sIdeles : Subgroup (IdeleGroup (𝓞 L) L) where
  carrier := {x | ∀ w ∉ primesAbove (𝓞 K) (𝓞 L) S,
    Valued.v (w.ideleFiniteCoord x : w.adicCompletion L) = 1}
  mul_mem' {x y} hx hy w hw := by
    rw [map_mul, Units.val_mul, map_mul, hx w hw, hy w hw, one_mul]
  one_mem' w _ := by rw [map_one, Units.val_one, map_one]
  inv_mem' {x} hx w hw := by
    rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀, hx w hw, inv_one]

variable {S}

/-- An idele is an `S`-idele exactly when its component at every finite place not above `S` has
valuation one. -/
@[simp]
theorem mem_sIdeles_iff {x : IdeleGroup (𝓞 L) L} :
    x ∈ sIdeles L S ↔ ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) ∉ S →
      Valued.v (w.ideleFiniteCoord x : w.adicCompletion L) = 1 := by
  simp [sIdeles]

/-- The `S`-ideles grow with `S`. -/
theorem sIdeles_mono {T : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ T) :
    sIdeles L S ≤ sIdeles L T := fun _ hx ↦
  mem_sIdeles_iff.2 fun w hw ↦ mem_sIdeles_iff.1 hx w fun hS ↦ hw (h hS)

/-- **Every idele is an `S`-idele for a finite set `S` of finite places**: its finite components
are units of the rings of integers at all but finitely many places. The set `S` may be taken to
contain any given finite set `S₀`. -/
theorem exists_finset_mem_sIdeles (S₀ : Finset (HeightOneSpectrum (𝓞 K)))
    (x : IdeleGroup (𝓞 L) L) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), S₀ ⊆ S ∧
      x ∈ sIdeles L (S : Set (HeightOneSpectrum (𝓞 K))) := by
  classical
  have hT : {w : HeightOneSpectrum (𝓞 L) |
      Valued.v ((x : AdeleRing (𝓞 L) L).2 w) ≠ 1}.Finite :=
    Filter.eventually_cofinite.1 (FiniteAdeleRing.isUnit_iff.1
      (x.isUnit.map (RingHom.snd (InfiniteAdeleRing L) (FiniteAdeleRing (𝓞 L) L)))).2
  refine ⟨S₀ ∪ (hT.image (HeightOneSpectrum.under (𝓞 K))).toFinset, Finset.subset_union_left,
    mem_sIdeles_iff.2 fun w hw ↦ ?_⟩
  rw [HeightOneSpectrum.coe_ideleFiniteCoord]
  by_contra h
  exact hw (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ⟨w, h, rfl⟩))

variable (S) in
/-- An idele whose finite components are all `1` is an `S`-idele. -/
theorem ofInfiniteIdele_mem_sIdeles (x : (InfiniteAdeleRing L)ˣ) :
    IdeleGroup.ofInfiniteIdele (𝓞 L) L x ∈ sIdeles L S :=
  mem_sIdeles_iff.2 fun w _ ↦ by
    rw [coe_ideleFiniteCoord, IdeleGroup.coe_ofInfiniteIdele]
    exact map_one _

variable (S) in
/-- A principal idele is an `S`-idele exactly when it comes from an `S`-unit of `L`, a unit at
every finite place of `L` not above `S`. -/
theorem unitEmbedding_mem_sIdeles_iff (a : Lˣ) :
    IdeleGroup.unitEmbedding (𝓞 L) L a ∈ sIdeles L S ↔
      a ∈ (primesAbove (𝓞 K) (𝓞 L) S).unit L :=
  IdeleGroup.forall_valued_ideleFiniteCoord_unitEmbedding_eq_one_iff a

/-- **The principal `S`-ideles are those of the `S`-units**: `Lˣ ∩ I_{L,S} = U_{L,S}`. This is
`NumberField.IdeleGroup.mem_principalSubgroup_iff_exists_mem_unit` read on `sIdeles L S`. -/
theorem mem_principalSubgroup_iff_exists_mem_unit_of_mem_sIdeles {x : IdeleGroup (𝓞 L) L}
    (hx : x ∈ sIdeles L S) :
    x ∈ IdeleGroup.principalSubgroup (𝓞 L) L ↔
      ∃ a ∈ (primesAbove (𝓞 K) (𝓞 L) S).unit L,
        IdeleGroup.unitEmbedding (𝓞 L) L a = x :=
  IdeleGroup.mem_principalSubgroup_iff_exists_mem_unit hx

/-- **Every idele class is the class of an `S`-idele**, when the classes of the primes of `L`
above `S` generate the ideal class group of `L`: `I_L = Lˣ · I_{L,S}`. This is
`NumberField.IdeleClassGroup.exists_valued_ideleFiniteCoord_eq_one_and_mk_eq` read on
`sIdeles L S`. -/
theorem exists_mem_sIdeles_mk_eq
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (primesAbove (𝓞 K) (𝓞 L) S)) = ⊤) (c : IdeleClassGroup (𝓞 L) L) :
    ∃ x ∈ sIdeles L S, (x : IdeleClassGroup (𝓞 L) L) = c :=
  IdeleClassGroup.exists_valued_ideleFiniteCoord_eq_one_and_mk_eq hS c

/-- The valuation of a component of `σ • x` is the valuation of the component of `x` at the place
`w'` with `σ w' = w`. This is read off the semi-local components above the place of `K` below
`w`, on which `σ` acts by `id ⊗ σ`. -/
private theorem valued_ideleFiniteCoord_smul [NumberField K] (σ : L ≃ₐ[K] L)
    (x : IdeleGroup (𝓞 L) L) {v : HeightOneSpectrum (𝓞 K)}
    (w w' : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal})
    (h : w.val.asIdeal = σ • w'.val.asIdeal) :
    Valued.v (w.val.ideleFiniteCoord (σ • x) : w.val.adicCompletion L) =
      Valued.v (w'.val.ideleFiniteCoord x : w'.val.adicCompletion L) := by
  have hmap (z : v.adicCompletion K ⊗[K] L) :
      Algebra.TensorProduct.map (AlgHom.id (v.adicCompletion K) (v.adicCompletion K))
        (σ : L →ₐ[K] L) z = Algebra.TensorProduct.baseChangeAutHom (v.adicCompletion K) L σ z := by
    induction z using TensorProduct.inductionOn with
    | tmul a y => simp
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  have hw := congrFun (semilocalEquiv_finiteAdeleSemilocalHom (v := v)
    (finiteAdeleEquiv L L σ.toRingEquiv (x : AdeleRing (𝓞 L) L).2)) w
  rw [finiteAdeleSemilocalHom_finiteAdeleEquiv, hmap, semilocalEquiv_baseChangeAutHom σ h,
    semilocalEquiv_finiteAdeleSemilocalHom] at hw
  rw [coe_ideleFiniteCoord, coe_idele_smul, adeleGaloisAction_apply, adeleEquiv_snd,
    ← hw, valued_completionCongr, coe_ideleFiniteCoord]

/-- The order of the finite component of `σ • x` at `w` is the order of `x` at `σ⁻¹ • w`. -/
@[simp]
theorem adicOrd_toFiniteIdele_smul (σ : L ≃ₐ[K] L) (x : IdeleGroup (𝓞 L) L)
    (w : HeightOneSpectrum (𝓞 L)) :
    FiniteAdeleRing.adicOrd (IdeleGroup.toFiniteIdele (𝓞 L) L (σ • x)) w =
      FiniteAdeleRing.adicOrd (IdeleGroup.toFiniteIdele (𝓞 L) L x) (σ⁻¹ • w) := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := NumberField.of_tower ℚ L K
  let v := w.under (𝓞 K)
  have hv : (σ⁻¹ • w).under (𝓞 K) = v := under_smul _ _
  let w' : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} :=
    ⟨σ⁻¹ • w, hv ▸ inferInstance⟩
  have h := valued_ideleFiniteCoord_smul σ x ⟨w, inferInstance⟩ w' (by
    simp [w', ← asIdeal_smul, smul_inv_smul])
  simpa only [FiniteAdeleRing.adicOrd_def, IdeleGroup.coe_toFiniteIdele, coe_ideleFiniteCoord] using
    congrArg (fun a ↦ -WithZero.log a) h

open IsDedekindDomain.FiniteAdeleRing in
/-- An idele with opposite orders at Galois-translated places is a quotient by a Galois
translate modulo ideles that are units at every finite place. Only the finite orders are
constrained, not the idele itself. -/
theorem exists_div_smul_div_mem_sIdeles_empty (σ : L ≃ₐ[K] L) (x : IdeleGroup (𝓞 L) L)
    (hx : ∀ w, adicOrd (IdeleGroup.toFiniteIdele (𝓞 L) L x) w +
      adicOrd (IdeleGroup.toFiniteIdele (𝓞 L) L x) (σ⁻¹ • w) = 0) :
    ∃ y : IdeleGroup (𝓞 L) L, x / (y / σ • y) ∈ sIdeles L (∅ : Set (HeightOneSpectrum (𝓞 K))) := by
  obtain ⟨y, hy⟩ := x.exists_adicOrd_toFiniteIdele_eq_max
  refine ⟨y, mem_sIdeles_iff.mpr fun w _ ↦ ?_⟩
  have hz : adicOrd (IdeleGroup.toFiniteIdele (𝓞 L) L (x / (y / σ • y))) w = 0 := by
    simp only [div_eq_mul_inv, map_mul, map_inv, adicOrd_mul, adicOrd_inv,
      adicOrd_toFiniteIdele_smul, hy]
    have := hx w
    omega
  simpa only [adicOrd_eq_zero_iff, IdeleGroup.coe_toFiniteIdele, coe_ideleFiniteCoord] using hz

/-- **The `S`-ideles are stable under the Galois action.** Since `S` is a set of places of `K`,
the places of `L` not above `S` are permuted by `Aut(L/K)`. -/
theorem smul_mem_sIdeles (σ : L ≃ₐ[K] L) {x : IdeleGroup (𝓞 L) L}
    (hx : x ∈ sIdeles L S) :
    σ • x ∈ sIdeles L S := by
  -- `K` embeds in the number field `L`, so it is a number field
  have : CharZero K := (algebraMap K L).charZero
  have : FiniteDimensional ℚ K :=
    Module.Finite.of_injective (algebraMap K L).toRatAlgHom.toLinearMap
      (algebraMap K L).injective
  have : NumberField K := ⟨⟩
  intro w hw
  set v := w.under (𝓞 K)
  let w₀ : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} := ⟨w, inferInstance⟩
  let w' := (liesOverEquivPrimesOver (𝓞 L) v).symm (σ⁻¹ • liesOverEquivPrimesOver (𝓞 L) v w₀)
  have h : w₀.val.asIdeal = σ • w'.val.asIdeal := by
    simp [w', liesOverEquivPrimesOver_symm_apply, coe_smul_primesOver_ringOfIntegers,
      liesOverEquivPrimesOver_apply, smul_inv_smul]
  rw [valued_ideleFiniteCoord_smul σ x w₀ w' h]
  have hv : w'.val.under (𝓞 K) = v := HeightOneSpectrum.ext (w'.property.over).symm
  rw [mem_primesAbove_iff] at hw
  exact hx w'.val (by rwa [mem_primesAbove_iff, hv])

variable (L S) in
/-- The Galois action of `Aut(L/K)` on the `S`-ideles, restricted from the action on ideles. -/
instance sIdelesMulDistribMulAction : MulDistribMulAction (L ≃ₐ[K] L) (sIdeles L S) :=
  letI : SMul (L ≃ₐ[K] L) (sIdeles L S) := ⟨fun σ x ↦ ⟨σ • x.val, smul_mem_sIdeles σ x.property⟩⟩
  Subtype.coe_injective.mulDistribMulAction (sIdeles L S).subtype fun _ _ ↦ rfl

/-- The Galois action on an `S`-idele is the Galois action on the underlying idele. -/
@[simp]
theorem coe_smul_sIdeles (σ : L ≃ₐ[K] L) (x : sIdeles L S) :
    ((σ • x : sIdeles L S) : IdeleGroup (𝓞 L) L) = σ • (x : IdeleGroup (𝓞 L) L) :=
  (rfl)

/-- **The `S`-units are stable under the Galois action**: they are the units whose principal
ideles are `S`-ideles. -/
theorem smul_mem_unit_primesAbove (σ : L ≃ₐ[K] L) {a : Lˣ}
    (ha : a ∈ (primesAbove (𝓞 K) (𝓞 L) S).unit L) :
    σ • a ∈ (primesAbove (𝓞 K) (𝓞 L) S).unit L := by
  rw [← unitEmbedding_mem_sIdeles_iff, ← smul_unitEmbedding]
  exact smul_mem_sIdeles σ ((unitEmbedding_mem_sIdeles_iff S a).2 ha)

variable (L S) in
/-- The Galois action of `Aut(L/K)` on the `S`-units of `L`, restricted from the action on
`Lˣ`. -/
instance unitPrimesAboveMulDistribMulAction :
    MulDistribMulAction (L ≃ₐ[K] L) ((primesAbove (𝓞 K) (𝓞 L) S).unit L) :=
  letI : SMul (L ≃ₐ[K] L) ((primesAbove (𝓞 K) (𝓞 L) S).unit L) :=
    ⟨fun σ a ↦ ⟨σ • a.val, smul_mem_unit_primesAbove σ a.property⟩⟩
  Subtype.coe_injective.mulDistribMulAction (Subgroup.subtype _) fun _ _ ↦ rfl

/-- The Galois action on an `S`-unit is the Galois action on the underlying unit. -/
@[simp]
theorem coe_smul_unit_primesAbove (σ : L ≃ₐ[K] L) (a : (primesAbove (𝓞 K) (𝓞 L) S).unit L) :
    ((σ • a : (primesAbove (𝓞 K) (𝓞 L) S).unit L) : Lˣ) = σ • (a : Lˣ) :=
  (rfl)

end TauCeti.GlobalNumberFields
