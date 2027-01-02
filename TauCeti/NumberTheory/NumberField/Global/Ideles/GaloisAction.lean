/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Transport
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction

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

If `σ` carries the finite place `w` of `L` to the finite place `w'`, then the coordinate of `σ • x`
at `w'` is the coordinate of `x` at `w`, transported along the isomorphism `L_w ≃ L_{w'}` that
extends `σ` (`IsDedekindDomain.HeightOneSpectrum.ideleFiniteCoord_smul`).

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
* `TauCeti.GlobalNumberFields.conjCharacter σ θ`: the conjugate `θ ∘ σ` of a character `θ` of
  `C_L`.
* `TauCeti.GlobalNumberFields.sIdeles L S`: the `S`-ideles of `L`.

## Main results

* `TauCeti.GlobalNumberFields.smul_unitEmbedding`: the action on principal ideles is the action
  on `Lˣ`.
* `TauCeti.GlobalNumberFields.smul_mem_principalSubgroup_iff`: `σ • x` is a principal idele if
  and only if `x` is.
* `TauCeti.GlobalNumberFields.faithfulSMul_ideleClassGroup`: `Aut(L/K)` acts faithfully on the
  idele class group of `L`.
* `IsDedekindDomain.HeightOneSpectrum.ideleFiniteCoord_smul`: the finite coordinates of `σ • x`.
* `IsDedekindDomain.HeightOneSpectrum.smul_ofAdicCompletion`: `σ` sends an idele concentrated at
  one finite place to an idele concentrated at the image of this place, and
  `NumberField.IdeleClassGroup.smul_ofAdicCompletion`: the same for idele classes.
* `IsDedekindDomain.HeightOneSpectrum.restrictNormalHom_smul_ofAdicCompletion`: the decomposition
  group of `w` acts on the ideles concentrated at `w` as the Galois group of `L_w/K_v`.
* `NumberField.IdeleClassGroup.restrictNormalHom_smul_ofAdicCompletion`: the same for the idele
  classes concentrated at `w`.
* `NumberField.IdeleClassGroup.eq_one_of_forall_smul_ofAdicCompletion_eq`: only the identity of
  `L/K` fixes all the idele classes concentrated at `w`.
* `NumberField.InfinitePlace.ideleInfiniteCoord_smul`,
  `NumberField.InfinitePlace.smul_ofCompletion`,
  `NumberField.IdeleClassGroup.smul_ofCompletion`: the analogues at an infinite place, for ideles
  and for idele classes.
* `TauCeti.GlobalNumberFields.ideleClassEquiv_smul`: transport of idele classes along a
  `K`-isomorphism is Galois equivariant.
* `TauCeti.GlobalNumberFields.isHomeomorph_ideleClassEquiv`: transport of idele classes along a
  field isomorphism is a homeomorphism.
* `TauCeti.GlobalNumberFields.ideleClass_restrictScalars_smul`: for `F ⊆ K ⊆ L`, the groups
  `Aut(L/K)` and `Aut(L/F)` act compatibly on idele classes.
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
open scoped AdeleGaloisAction Pointwise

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

/-- The Galois action of `σ` on an idele is the transport along the field automorphism `σ`. -/
theorem idele_smul_eq_unitsMap_adeleEquiv (σ : L ≃ₐ[K] L) (x : IdeleGroup (𝓞 L) L) :
    σ • x = Units.map (adeleEquiv L L σ.toRingEquiv).toMonoidHom x :=
  Units.ext <| (coe_idele_smul σ x).trans (adeleGaloisAction_apply K L σ _)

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

/-- The idele with infinite part `σ a` and finite part `1` is `σ` applied to the idele with
infinite part `a` and finite part `1`. -/
theorem ofInfiniteIdele_map_infiniteAdeleGaloisAction (σ : L ≃ₐ[K] L)
    (a : (InfiniteAdeleRing L)ˣ) :
    IdeleGroup.ofInfiniteIdele (𝓞 L) L (Units.map (infiniteAdeleGaloisAction K L σ : _ →* _) a) =
      σ • IdeleGroup.ofInfiniteIdele (𝓞 L) L a := by
  refine Units.ext ?_
  rw [coe_idele_smul]
  refine Prod.ext ?_ ?_
  · rw [adeleGaloisAction_fst, IdeleGroup.coe_ofInfiniteIdele, IdeleGroup.coe_ofInfiniteIdele,
      Units.coe_map, MonoidHom.coe_ofClass]
  · rw [adeleGaloisAction_snd, IdeleGroup.coe_ofInfiniteIdele, IdeleGroup.coe_ofInfiniteIdele]
    exact (map_one _).symm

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

/-- An idele `σ • x` is principal if and only if `x` is. -/
theorem smul_mem_principalSubgroup_iff (σ : L ≃ₐ[K] L) {x : IdeleGroup (𝓞 L) L} :
    σ • x ∈ IdeleGroup.principalSubgroup (𝓞 L) L ↔ x ∈ IdeleGroup.principalSubgroup (𝓞 L) L :=
  ⟨fun h ↦ by simpa using smul_mem_principalSubgroup σ⁻¹ h, smul_mem_principalSubgroup σ⟩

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

/-- **The Galois action on idele classes is faithful**: the identity is the only automorphism of
`L/K` that fixes all idele classes of `L`. -/
instance faithfulSMul_ideleClassGroup : FaithfulSMul (L ≃ₐ[K] L) (IdeleClassGroup (𝓞 L) L) := by
  refine ⟨fun {σ τ} h ↦ AlgEquiv.ext fun a ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero, map_zero]
  -- Compare `σ` and `τ` on the class of the idele with finite part `a` and infinite part `1`. If
  -- they agree there, then `(σ a)⁻¹ * τ a` in the finite part and `1` in the infinite part is a
  -- principal idele, so `σ a = τ a`.
  let x (b : Lˣ) :=
    IdeleGroup.ofFiniteIdele (𝓞 L) L (FiniteAdeleRing.unitEmbedding (𝓞 L) L b)
  have hx (ρ : L ≃ₐ[K] L) (b : Lˣ) : ρ • x b = x (ρ • b) := by
    rw [← ofFiniteIdele_map_finiteAdeleGaloisAction]
    refine congrArg _ (Units.ext ?_)
    simp [AlgEquiv.smul_units_def]
  have hστ := h (x (.mk0 a ha) : IdeleClassGroup (𝓞 L) L)
  rw [ideleClass_smul_mk, ideleClass_smul_mk, hx, hx, QuotientGroup.eq] at hστ
  obtain ⟨b, hb⟩ := hστ
  rw [← map_inv, ← map_mul, ← map_inv, ← map_mul] at hb
  have hb' := congrArg Units.val hb
  rw [IdeleGroup.coe_ofFiniteIdele, IdeleGroup.val_unitEmbedding_apply,
    FiniteAdeleRing.unitEmbedding_apply] at hb'
  -- the infinite part shows that `b = 1`, and then the finite part shows that `σ a = τ a`
  have hb₁ : b = 1 := Units.ext <| (algebraMap L (InfiniteAdeleRing L)).injective <| by
    rw [← AdeleRing.algebraMap_fst_def (𝓞 L), hb', Units.val_one, map_one]
  rw [hb₁, Units.val_one, map_one] at hb'
  have h₂ : (σ • Units.mk0 a ha)⁻¹ * τ • Units.mk0 a ha = 1 :=
    Units.ext <| FiniteAdeleRing.algebraMap_injective L (RingOfIntegers.not_isField L) <| by
      rw [Units.val_one, map_one]
      exact (congrArg Prod.snd hb').symm.trans Prod.snd_one
  exact congrArg Units.val (inv_mul_eq_one.1 h₂)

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

/-! ### Coordinates of a conjugate idele at the finite places -/

section FiniteCoord

variable (σ : L ≃ₐ[K] L) {w w' : HeightOneSpectrum (𝓞 L)}
  (h : ∀ a, w'.valuation L (σ a) = w.valuation L a)

/-- **Coordinates of a conjugate idele.** If `σ` carries the valuation of `w` to the valuation of
`w'`, then the coordinate of `σ • x` at `w'` is the coordinate of `x` at `w`, transported along the
isomorphism `L_w ≃ L_{w'}` that extends `σ`. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.ideleFiniteCoord_smul
    (x : IdeleGroup (𝓞 L) L) :
    w'.ideleFiniteCoord (σ • x) =
      Units.map (adicCompletionCongr w w' σ.toRingEquiv h).toMonoidHom (w.ideleFiniteCoord x) := by
  rw [idele_smul_eq_unitsMap_adeleEquiv, ideleFiniteCoord_unitsMap_adeleEquiv]

include h in
/-- If `σ` carries the valuation of `w` to the valuation of `w'`, then the coordinate of `σ • x`
at `w'` has the valuation of the coordinate of `x` at `w`. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.valued_ideleFiniteCoord_smul
    (x : IdeleGroup (𝓞 L) L) :
    Valued.v (w'.ideleFiniteCoord (σ • x) : w'.adicCompletion L) =
      Valued.v (w.ideleFiniteCoord x : w.adicCompletion L) := by
  rw [idele_smul_eq_unitsMap_adeleEquiv]
  exact valued_ideleFiniteCoord_unitsMap_adeleEquiv _ h x

/-- **Conjugating a local idele.** If `σ` carries the valuation of `w` to the valuation of `w'`,
then `σ` sends the idele with coordinate `u` at `w` and `1` elsewhere to the idele with the
transported coordinate at `w'` and `1` elsewhere. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.smul_ofAdicCompletion
    (u : (w.adicCompletion L)ˣ) :
    σ • IdeleGroup.ofAdicCompletion (𝓞 L) L w u =
      IdeleGroup.ofAdicCompletion (𝓞 L) L w'
        (Units.map (adicCompletionCongr w w' σ.toRingEquiv h).toMonoidHom u) := by
  rw [idele_smul_eq_unitsMap_adeleEquiv]
  exact unitsMap_adeleEquiv_ofAdicCompletion _ h u

open scoped AdicCompletionExtension in
/-- **The decomposition group acts on the ideles concentrated at `w` through `L_w`.** For `L/K`
Galois, the restriction to `L` of an automorphism `σ` of `L_w/K_v` sends the idele with coordinate
`u` at `w` and `1` elsewhere to the idele with coordinate `σ u` at `w` and `1` elsewhere. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.restrictNormalHom_smul_ofAdicCompletion
    [NumberField K] [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal]
    (σ : w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L)
    (u : (w.adicCompletion L)ˣ) :
    (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K) σ •
        IdeleGroup.ofAdicCompletion (𝓞 L) L w u =
      IdeleGroup.ofAdicCompletion (𝓞 L) L w (σ • u) := by
  obtain ⟨g, rfl⟩ := decompositionHom_surjective v w σ
  rw [restrictNormalHom_restrictScalarsHom_decompositionHom, smul_ofAdicCompletion (g : L ≃ₐ[K] L)
    (mem_stabilizer_asIdeal_iff_forall_valuation_eq.1 g.property)]
  refine congrArg _ (Units.ext ?_)
  rw [Units.coe_map, AlgEquiv.smul_units_def, Units.coe_map]
  exact (decompositionHom_apply_eq_adicCompletionCongr g (u : w.adicCompletion L)).symm

/-- **The action on idele classes concentrated at one finite place.** The idele-class form of
`IsDedekindDomain.HeightOneSpectrum.smul_ofAdicCompletion`. -/
theorem _root_.NumberField.IdeleClassGroup.smul_ofAdicCompletion (u : (w.adicCompletion L)ˣ) :
    σ • IdeleClassGroup.ofAdicCompletion (𝓞 L) L w u =
      IdeleClassGroup.ofAdicCompletion (𝓞 L) L w'
        (Units.map (adicCompletionCongr w w' σ.toRingEquiv h).toMonoidHom u) := by
  rw [IdeleClassGroup.ofAdicCompletion_apply, ideleClass_smul_mk,
    HeightOneSpectrum.smul_ofAdicCompletion σ h u, IdeleClassGroup.ofAdicCompletion_apply]

open scoped AdicCompletionExtension in
/-- **The decomposition group acts on the idele classes concentrated at `w` through `L_w`.** The
idele-class form of `IsDedekindDomain.HeightOneSpectrum.restrictNormalHom_smul_ofAdicCompletion`. -/
theorem _root_.NumberField.IdeleClassGroup.restrictNormalHom_smul_ofAdicCompletion
    [NumberField K] [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal]
    (σ : w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L)
    (u : (w.adicCompletion L)ˣ) :
    (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K) σ •
        IdeleClassGroup.ofAdicCompletion (𝓞 L) L w u =
      IdeleClassGroup.ofAdicCompletion (𝓞 L) L w (σ • u) := by
  rw [IdeleClassGroup.ofAdicCompletion_apply, ideleClass_smul_mk,
    HeightOneSpectrum.restrictNormalHom_smul_ofAdicCompletion w σ u,
    IdeleClassGroup.ofAdicCompletion_apply]

/-- **The Galois action on the idele classes concentrated at one place is faithful**: an
automorphism `σ` of `L/K` that fixes the classes of all the ideles concentrated at `w` is the
identity. -/
theorem _root_.NumberField.IdeleClassGroup.eq_one_of_forall_smul_ofAdicCompletion_eq
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[K] L)
    (hσ : ∀ u, σ • IdeleClassGroup.ofAdicCompletion (𝓞 L) L w u =
      IdeleClassGroup.ofAdicCompletion (𝓞 L) L w u) : σ = 1 := by
  simp only [IdeleClassGroup.ofAdicCompletion_apply, ideleClass_smul_mk] at hσ
  have h := valuation_apply_eq_of_asIdeal_eq_smul σ (asIdeal_smul σ w)
  -- The idele with component `x ∈ Lˣ` at `w` has at `σ w` both the coordinate `σ x` and its own.
  have hx (x : Lˣ) : (algebraMap L ((σ • w).adicCompletion L) (σ x)) =
      (σ • w).ideleFiniteCoord (IdeleGroup.ofAdicCompletion (𝓞 L) L w
        (Units.map (algebraMap L (w.adicCompletion L)).toMonoidHom x)) := by
    have h1 := smul_ofAdicCompletion σ h
      (Units.map (algebraMap L (w.adicCompletion L)).toMonoidHom x)
    have h2 : IdeleGroup.ofAdicCompletion (𝓞 L) L (σ • w) _ =
        IdeleGroup.ofAdicCompletion (𝓞 L) L w _ :=
      IdeleGroup.eq_of_mk_eq_of_fst_eq ((congrArg _ h1.symm).trans (hσ _))
        (by simp only [IdeleGroup.val_ofAdicCompletion_apply])
    rw [← h2, ideleFiniteCoord_ofAdicCompletion_self, Units.coe_map, Units.coe_map]
    exact (adicCompletionCongr_algebraMap (σ := σ.toRingEquiv) h (x : L)).symm
  by_cases hw : σ • w = w
  · refine AlgEquiv.ext fun x ↦ ?_
    obtain rfl | hx0 := eq_or_ne x 0
    · simp
    refine (algebraMap L ((σ • w).adicCompletion L)).injective ((hx (Units.mk0 x hx0)).trans ?_)
    rw [hw, ideleFiniteCoord_ofAdicCompletion_self]
    simp
  · -- Otherwise the coordinate at `σ w` is `1`, which is absurd for `x = 2`.
    have h2 := hx (Units.mk0 2 two_ne_zero)
    rw [ideleFiniteCoord_ofAdicCompletion_of_ne _ hw, Units.val_one, Units.val_mk0, map_ofNat,
      map_ofNat] at h2
    exact absurd h2 (OfNat.ofNat_ne_one 2)

end FiniteCoord

/-! ### Coordinates of a conjugate idele at the infinite places -/

section InfiniteCoord

variable (σ : L ≃ₐ[K] L) {w w' : InfinitePlace L} (h : ∀ a, w' (σ a) = w a)

/-- **Infinite coordinates of a conjugate idele.** If `σ` carries the absolute value of `w` to that
of `w'`, then the coordinate of `σ • x` at `w'` is the coordinate of `x` at `w`, transported along
the isomorphism `L_w ≃ L_{w'}` that extends `σ`. -/
theorem _root_.NumberField.InfinitePlace.ideleInfiniteCoord_smul (x : IdeleGroup (𝓞 L) L) :
    w'.ideleInfiniteCoord (σ • x) =
      Units.map (AbsoluteValue.Completion.congr σ.toRingEquiv h).toMonoidHom
        (w.ideleInfiniteCoord x) := by
  rw [idele_smul_eq_unitsMap_adeleEquiv, ideleInfiniteCoord_unitsMap_adeleEquiv]

/-- **Conjugating an idele concentrated at an infinite place.** If `σ` carries the absolute value of
`w` to that of `w'`, then `σ` sends the idele with coordinate `u` at `w` and `1` elsewhere to the
idele with the transported coordinate at `w'` and `1` elsewhere. -/
theorem _root_.NumberField.InfinitePlace.smul_ofCompletion (u : w.Completionˣ) :
    σ • IdeleGroup.ofCompletion (𝓞 L) L w u =
      IdeleGroup.ofCompletion (𝓞 L) L w'
        (Units.map (AbsoluteValue.Completion.congr σ.toRingEquiv h).toMonoidHom u) := by
  rw [idele_smul_eq_unitsMap_adeleEquiv]
  exact unitsMap_adeleEquiv_ofCompletion _ h u

/-- **Conjugating an idele class concentrated at an infinite place**: the version of
`NumberField.InfinitePlace.smul_ofCompletion` for idele classes. -/
theorem _root_.NumberField.IdeleClassGroup.smul_ofCompletion (u : w.Completionˣ) :
    σ • IdeleClassGroup.ofCompletion (𝓞 L) L w u =
      IdeleClassGroup.ofCompletion (𝓞 L) L w'
        (Units.map (AbsoluteValue.Completion.congr σ.toRingEquiv h).toMonoidHom u) := by
  simp only [IdeleClassGroup.ofCompletion_apply]
  rw [ideleClass_smul_mk, InfinitePlace.smul_ofCompletion σ h]

end InfiniteCoord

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

/-- For `F ⊆ K ⊆ L`, an element of `Aut(L/K)` and its restriction of scalars in `Aut(L/F)` act in
the same way on the idele classes of `L`. -/
@[simp]
theorem ideleClass_restrictScalars_smul (F : Type*) [Field F] [Algebra F K] [Algebra F L]
    [IsScalarTower F K L] (σ : L ≃ₐ[K] L) (c : IdeleClassGroup (𝓞 L) L) :
    σ.restrictScalars F • c = σ • c := by
  rw [ideleClass_smul_eq_ideleClassEquiv, ideleClass_smul_eq_ideleClassEquiv]
  exact congrArg (ideleClassEquiv · c) (RingEquiv.ext fun x ↦ σ.restrictScalars_apply F x)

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

/-- **Conjugate characters.** For `σ ∈ Aut(L/K)` and a continuous homomorphism `θ` on the idele
class group of `L`, for instance a Hecke character, this is `θ ∘ σ`. -/
def conjCharacter {A : Type*} [Monoid A] [TopologicalSpace A] (σ : L ≃ₐ[K] L)
    (θ : IdeleClassGroup (𝓞 L) L →ₜ* A) : IdeleClassGroup (𝓞 L) L →ₜ* A :=
  θ.comp ⟨MulDistribMulAction.toMonoidHom _ σ, continuous_ideleClass_smul σ⟩

section ConjCharacter

variable {A : Type*} [TopologicalSpace A]

/-- The values of the conjugate character `θ ∘ σ`. -/
@[simp]
theorem conjCharacter_apply [Monoid A] (σ : L ≃ₐ[K] L) (θ : IdeleClassGroup (𝓞 L) L →ₜ* A)
    (c : IdeleClassGroup (𝓞 L) L) : conjCharacter σ θ c = θ (σ • c) :=
  (rfl)

/-- Conjugation by the identity does nothing. -/
@[simp]
theorem conjCharacter_one_left [Monoid A] (θ : IdeleClassGroup (𝓞 L) L →ₜ* A) :
    conjCharacter (1 : L ≃ₐ[K] L) θ = θ :=
  ContinuousMonoidHom.ext fun c ↦ by simp

/-- Conjugating by `τ` and then by `σ` is conjugating by `τ σ`, as `θ ∘ τ ∘ σ = θ ∘ (τ σ)`. -/
@[simp]
theorem conjCharacter_conjCharacter [Monoid A] (σ τ : L ≃ₐ[K] L)
    (θ : IdeleClassGroup (𝓞 L) L →ₜ* A) :
    conjCharacter σ (conjCharacter τ θ) = conjCharacter (τ * σ) θ :=
  ContinuousMonoidHom.ext fun c ↦ by simp [mul_smul]

/-- The conjugate of the trivial character is trivial. -/
@[simp]
theorem conjCharacter_one_right [Monoid A] (σ : L ≃ₐ[K] L) :
    conjCharacter σ (1 : IdeleClassGroup (𝓞 L) L →ₜ* A) = 1 :=
  ContinuousMonoidHom.ext fun c ↦ by simp

/-- Conjugation is compatible with products of characters. -/
@[simp]
theorem conjCharacter_mul [CommMonoid A] [ContinuousMul A] (σ : L ≃ₐ[K] L)
    (θ η : IdeleClassGroup (𝓞 L) L →ₜ* A) :
    conjCharacter σ (θ * η) = conjCharacter σ θ * conjCharacter σ η :=
  ContinuousMonoidHom.ext fun c ↦ by simp

/-- Conjugation is compatible with powers of characters. -/
@[simp]
theorem conjCharacter_pow [CommMonoid A] [ContinuousMul A] (σ : L ≃ₐ[K] L)
    (θ : IdeleClassGroup (𝓞 L) L →ₜ* A) (n : ℕ) :
    conjCharacter σ (θ ^ n) = conjCharacter σ θ ^ n :=
  ContinuousMonoidHom.ext fun c ↦ by simp

/-- Conjugation is compatible with inverses of characters. -/
@[simp]
theorem conjCharacter_inv [CommGroup A] [IsTopologicalGroup A] (σ : L ≃ₐ[K] L)
    (θ : IdeleClassGroup (𝓞 L) L →ₜ* A) : conjCharacter σ θ⁻¹ = (conjCharacter σ θ)⁻¹ :=
  ContinuousMonoidHom.ext fun c ↦ by simp

end ConjCharacter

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

/-- **The `S`-ideles are stable under the Galois action.** Since `S` is a set of places of `K`,
the places of `L` not above `S` are permuted by `Aut(L/K)`. -/
theorem smul_mem_sIdeles (σ : L ≃ₐ[K] L) {x : IdeleGroup (𝓞 L) L}
    (hx : x ∈ sIdeles L S) :
    σ • x ∈ sIdeles L S := by
  intro w hw
  rw [valued_ideleFiniteCoord_smul σ (w := σ⁻¹ • w)
    (valuation_apply_eq_of_asIdeal_eq_smul σ (by rw [asIdeal_smul, smul_inv_smul]))]
  exact hx _ (by rwa [mem_primesAbove_iff, under_smul, ← mem_primesAbove_iff])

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
