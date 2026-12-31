/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Extension
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction

import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.DecompositionGroup

/-!
# Galois descent for ideles and idele classes

For an extension of number fields `L/K`, the extension map of ideles `I_K → I_L` is injective
(`ideleExtension_injective`), and its image is fixed by every automorphism of `L/K`
(`smul_ideleExtension`). When `L/K` is Galois, its image is the set of ideles of `L` fixed by
`Gal(L/K)` (`mem_range_ideleExtension_iff`):

```text
I_K = (I_L)^{Gal(L/K)}.
```

Both are the corresponding statements for adeles (`adeleExtension_injective`,
`mem_range_adeleExtension_iff`), applied to an idele and to its inverse.

The same holds for idele classes. The extension map `C_K → C_L` is injective
(`ideleClassExtension_injective`), and for `L/K` Galois its image is the set of idele classes fixed
by `Gal(L/K)` (`mem_range_ideleClassExtension_iff`). The second statement uses Hilbert's Theorem 90.

## Main results

* `TauCeti.GlobalNumberFields.ideleExtension_injective`: the extension map of ideles is
  injective.
* `TauCeti.GlobalNumberFields.smul_ideleExtension`: the ideles extended from `K` are fixed by
  every automorphism of `L/K`.
* `TauCeti.GlobalNumberFields.mem_range_ideleExtension_iff`: for `L/K` Galois, an idele of `L`
  is extended from `K` exactly when it is fixed by `Gal(L/K)`.
* `TauCeti.GlobalNumberFields.ideleClassEquiv_ideleClassExtension`: transport of idele classes
  along field isomorphisms commutes with extension.
* `TauCeti.GlobalNumberFields.smul_ideleClassExtension_eq_ideleClassExtension_smul`: for
  `F ⊆ K ⊆ L` with `K/F` normal, `Aut(L/F)` acts on idele classes extended from `K` through its
  restriction to `K`.
* `TauCeti.GlobalNumberFields.ideleExtension_ofAdicCompletion_eq_prod_smul`: for `L/K` Galois, the
  extension to `L` of an idele concentrated at `v` is the product of the conjugates of an idele
  concentrated at one place above `v`, and
  `TauCeti.GlobalNumberFields.ideleClassExtension_ofAdicCompletion_eq_prod_smul`: the same for idele
  classes.
* `TauCeti.GlobalNumberFields.ideleClassExtension_injective`: the extension map of idele classes is
  injective.
* `TauCeti.GlobalNumberFields.mem_range_ideleClassExtension_iff`: for `L/K` Galois, an idele class
  of `L` is extended from `K` exactly when it is fixed by `Gal(L/K)`.
* `TauCeti.GlobalNumberFields.ideleClassExtension_bijective`: when `algebraMap K L` is
  surjective, extension of idele classes is bijective.
* `TauCeti.GlobalNumberFields.ideleClassExtension_ofCompletion_eq_prod_smul`: for `L/K` Galois, the
  extension of an idele class concentrated at one infinite place, as a product of conjugates.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §2.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped AdeleGaloisAction AdicCompletionExtension Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti.GlobalNumberFields

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **The extension map of ideles is injective.** -/
theorem ideleExtension_injective : Function.Injective (ideleExtension K L) := fun a b h ↦
  Units.ext <| adeleExtension_injective K L <| by
    rw [← coe_ideleExtension, ← coe_ideleExtension, h]

variable {K L} in
/-- **Ideles extended from `K` are fixed by `Aut(L/K)`**: `σ • x = x` for an idele `x` of `K`,
extended to `L`, and an automorphism `σ` of `L/K`. -/
@[simp]
theorem smul_ideleExtension (σ : L ≃ₐ[K] L) (x : IdeleGroup (𝓞 K) K) :
    σ • ideleExtension K L x = ideleExtension K L x :=
  Units.ext <| by rw [coe_idele_smul, coe_ideleExtension, adeleGaloisAction_adeleExtension]

/-- **Galois descent for ideles**: for a Galois extension `L/K`, an idele of `L` is extended from
an idele of `K` exactly when it is fixed by every element of `Gal(L/K)`. -/
theorem mem_range_ideleExtension_iff [IsGalois K L] {a : IdeleGroup (𝓞 L) L} :
    a ∈ (ideleExtension K L).range ↔
      ∀ σ : L ≃ₐ[K] L, adeleGaloisAction K L σ a = a := by
  refine ⟨?_, fun ha ↦ ?_⟩
  · rintro ⟨b, rfl⟩ σ
    rw [coe_ideleExtension]
    exact adeleGaloisAction_adeleExtension K L σ b
  -- The inverse of a fixed idele is fixed, so both the idele and its inverse descend.
  have ha' (σ : L ≃ₐ[K] L) :
      adeleGaloisAction K L σ (a⁻¹ : IdeleGroup (𝓞 L) L) = (a⁻¹ : IdeleGroup (𝓞 L) L) :=
    Units.eq_inv_of_mul_eq_one_left (by rw [← ha σ, ← map_mul, Units.mul_inv, map_one])
  obtain ⟨b, hb⟩ := (mem_range_adeleExtension_iff K L).2 ha
  obtain ⟨c, hc⟩ := (mem_range_adeleExtension_iff K L).2 ha'
  have hbc : b * c = 1 :=
    adeleExtension_injective K L (by rw [map_mul, hb, hc, Units.mul_inv, map_one])
  refine ⟨⟨b, c, hbc, mul_comm c b ▸ hbc⟩, Units.ext ?_⟩
  rw [coe_ideleExtension]
  exact hb

variable {K L} in
/-- The places of `L` above `v` are the conjugates of one of them, `w`, by representatives `t i` of
the cosets in `Gal(L/K)` of the decomposition group of `w`. -/
private theorem bijective_smul_of_bijective_mk [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)}
    {w : HeightOneSpectrum (𝓞 L)} [w.asIdeal.LiesOver v.asIdeal] {ι : Type*} {t : ι → L ≃ₐ[K] L}
    (ht : Function.Bijective fun i ↦
      (t i : (L ≃ₐ[K] L) ⧸ MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal)) :
    Function.Bijective fun i ↦
      (⟨t i • w, HeightOneSpectrum.asIdeal_smul (t i) w ▸ inferInstance⟩ :
        {w' : HeightOneSpectrum (𝓞 L) // w'.asIdeal.LiesOver v.asIdeal}) := by
  have ht' (g g' : L ≃ₐ[K] L) :
      (g : (L ≃ₐ[K] L) ⧸ MulAction.stabilizer _ w.asIdeal) = g' ↔ g • w = g' • w := by
    rw [← HeightOneSpectrum.stabilizer_eq_stabilizer_asIdeal]
    exact QuotientGroup.eq.trans (TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer w g g').symm
  refine ⟨fun i j h ↦ ht.1 ((ht' _ _).2 (congrArg Subtype.val h)), fun ⟨w', hw'⟩ ↦ ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g : L ≃ₐ[K] L, g • w = w' :=
    (Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.asIdeal w'.asIdeal (L ≃ₐ[K] L)).imp
      fun g hg ↦ HeightOneSpectrum.ext ((HeightOneSpectrum.asIdeal_smul g w).trans hg)
  exact (ht.2 g).imp fun i hi ↦ Subtype.ext ((ht' _ _).1 hi)

variable {K L} in
/-- **The extension to `L` of an idele concentrated at `v` is a product of conjugates.** Let `L/K`
be Galois, `w` a place of `L` above `v`, and `t i` a family of representatives of the cosets in
`Gal(L/K)` of the decomposition group of `w`. For `u ∈ K_vˣ`, the extension to `L` of the idele with
component `u` at `v` and `1` elsewhere is the product of the conjugates by the `t i` of the idele
with component `u` at `w` and `1` elsewhere. -/
theorem ideleExtension_ofAdicCompletion_eq_prod_smul [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    {ι : Type*} [Fintype ι] {t : ι → L ≃ₐ[K] L}
    (ht : Function.Bijective fun i ↦
      (t i : (L ≃ₐ[K] L) ⧸ MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal))
    (u : (v.adicCompletion K)ˣ) :
    ideleExtension K L (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) =
      ∏ i, t i • IdeleGroup.ofAdicCompletion (𝓞 L) L w
        (Units.map (HeightOneSpectrum.adicCompletionExtension K L v w).toMonoidHom u) := by
  rw [ideleExtension_ofAdicCompletion, ← finprod_eq_prod_of_fintype]
  refine (finprod_eq_of_bijective _ (bijective_smul_of_bijective_mk ht) fun i ↦ ?_).symm
  have hi := HeightOneSpectrum.asIdeal_smul (t i) w
  have : (t i • w).asIdeal.LiesOver v.asIdeal := hi ▸ inferInstance
  rw [HeightOneSpectrum.smul_ofAdicCompletion (t i)
    (HeightOneSpectrum.valuation_apply_eq_of_asIdeal_eq_smul (t i) hi)]
  -- The isomorphism `L_w ≃ L_{t i • w}` that extends `t i` is the identity on `K_v`.
  refine congrArg _ (Units.ext ?_)
  have h := (HeightOneSpectrum.completionCongr v (t i) (w := w) hi).commutes
    (u : v.adicCompletion K)
  rw [HeightOneSpectrum.completionCongr_apply_eq_adicCompletionCongr] at h
  simpa using h

/-- **Transport of idele classes commutes with extension**: if ring isomorphisms `e : K ≃+* K'` and
`f : L ≃+* L'` are compatible with `K → L` and `K' → L'`, then extending an idele class of `K` to
`L` and transporting it along `f` is transporting it along `e` and extending it to `L'`. -/
theorem ideleClassEquiv_ideleClassExtension {K' L' : Type*} [Field K'] [NumberField K'] [Field L']
    [NumberField L'] [Algebra K' L'] {e : K ≃+* K'} {f : L ≃+* L'}
    (hef : ∀ x, f (algebraMap K L x) = algebraMap K' L' (e x)) (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassEquiv f (ideleClassExtension K L c) =
      ideleClassExtension K' L' (ideleClassEquiv e c) := by
  induction c using QuotientGroup.induction_on with | H a => ?_
  rw [ideleClassExtension_mk, ideleClassEquiv_mk, ideleClassEquiv_mk, ideleClassExtension_mk]
  refine congrArg _ (Units.ext ?_)
  rw [Units.coe_map, coe_ideleExtension, coe_ideleExtension, Units.coe_map]
  -- `RingEquiv.toMonoidHom` is an abbreviation, so its coercion is that of the ring equivalence.
  exact adeleEquiv_adeleExtension K L hef _

section Tower

variable {F K L : Type*} [Field F] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L] [Normal F K]

/-- For `F ⊆ K ⊆ L` with `K/F` normal, `σ ∈ Aut(L/F)` acts on an idele class extended from `K`
through its restriction to `K`. -/
theorem smul_ideleClassExtension_eq_ideleClassExtension_smul (σ : L ≃ₐ[F] L)
    (c : IdeleClassGroup (𝓞 K) K) :
    σ • ideleClassExtension K L c = ideleClassExtension K L (σ.restrictNormal K • c) := by
  rw [ideleClass_smul_eq_ideleClassEquiv, ideleClass_smul_eq_ideleClassEquiv]
  exact ideleClassEquiv_ideleClassExtension K L
    (fun y ↦ (σ.restrictNormal_commutes K y).symm) c

end Tower

variable {K L} in
/-- **Idele classes extended from `K` are fixed by `Aut(L/K)`.** -/
@[simp]
theorem smul_ideleClassExtension (σ : L ≃ₐ[K] L) (c : IdeleClassGroup (𝓞 K) K) :
    σ • ideleClassExtension K L c = ideleClassExtension K L c := by
  rw [ideleClass_smul_eq_ideleClassEquiv,
    ideleClassEquiv_ideleClassExtension K L (e := .refl K) σ.commutes, ideleClassEquiv_refl,
    MulEquiv.refl_apply]

variable {K L} in
/-- **The extension to `L` of an idele class concentrated at `v` is a product of conjugates**: the
version of `ideleExtension_ofAdicCompletion_eq_prod_smul` for idele classes. -/
theorem ideleClassExtension_ofAdicCompletion_eq_prod_smul [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    {ι : Type*} [Fintype ι] {t : ι → L ≃ₐ[K] L}
    (ht : Function.Bijective fun i ↦
      (t i : (L ≃ₐ[K] L) ⧸ MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal))
    (u : (v.adicCompletion K)ˣ) :
    ideleClassExtension K L (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) =
      ∏ i, t i • IdeleClassGroup.ofAdicCompletion (𝓞 L) L w
        (Units.map (HeightOneSpectrum.adicCompletionExtension K L v w).toMonoidHom u) := by
  simp only [IdeleClassGroup.ofAdicCompletion_apply, ideleClass_smul_mk]
  rw [ideleClassExtension_mk, ideleExtension_ofAdicCompletion_eq_prod_smul v w ht,
    QuotientGroup.mk_prod]

private theorem ideleClassExtension_injective_of_isGalois [IsGalois K L] :
    Function.Injective (ideleClassExtension K L) := by
  refine (injective_iff_map_eq_one _).2 fun x hx ↦ ?_
  induction x using QuotientGroup.induction_on with | H a => ?_
  rw [ideleClassExtension_mk, QuotientGroup.eq_one_iff] at hx
  obtain ⟨y, hy⟩ := hx
  -- The extended idele is fixed by `Gal(L/K)`, so the element `y` that it comes from lies in `K`.
  have hfix (σ : L ≃ₐ[K] L) : σ (y : L) = y := by
    have h : σ • y = y := IdeleGroup.unitEmbedding_injective (𝓞 L) L <| by
      rw [← smul_unitEmbedding, hy, smul_ideleExtension]
    simpa [AlgEquiv.smul_units_def] using congrArg Units.val h
  obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (y : L)).2 hfix
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact y.ne_zero (by rw [← hc, map_zero])
  rw [QuotientGroup.eq_one_iff]
  refine ⟨Units.mk0 c hc0, ideleExtension_injective K L ?_⟩
  rw [ideleExtension_unitEmbedding, ← hy]
  exact congrArg _ (Units.ext hc)

/-- **The extension map of idele classes `C_K → C_L` is injective.** -/
theorem ideleClassExtension_injective : Function.Injective (ideleClassExtension K L) := by
  -- It is enough to show this for the composite with the extension to the normal closure of `L/K`.
  let N := IntermediateField.normalClosure K L (AlgebraicClosure L)
  have : NumberField N := .of_module_finite K N
  have : IsGalois K N := {}
  have h := ideleClassExtension_injective_of_isGalois K N
  rw [← ideleClassExtension_comp K L N] at h
  exact Function.Injective.of_comp h

/-- **Galois descent for idele classes**: for a Galois extension `L/K`, an idele class of `L` is
extended from an idele class of `K` exactly when it is fixed by every element of `Gal(L/K)`. In
other words `C_K = (C_L)^{Gal(L/K)}`. -/
theorem mem_range_ideleClassExtension_iff [IsGalois K L] {c : IdeleClassGroup (𝓞 L) L} :
    c ∈ (ideleClassExtension K L).range ↔ ∀ σ : L ≃ₐ[K] L, σ • c = c := by
  refine ⟨?_, fun hc ↦ ?_⟩
  · rintro ⟨b, rfl⟩ σ
    exact smul_ideleClassExtension σ b
  induction c using QuotientGroup.induction_on with | H a => ?_
  -- `σ a / a` is a principal idele, and by Hilbert 90 the cocycle `y` of units is a coboundary.
  have hy (σ : L ≃ₐ[K] L) : ∃ y : Lˣ, IdeleGroup.unitEmbedding (𝓞 L) L y = σ • a / a := by
    have h := hc σ
    rwa [ideleClass_smul_mk, ← div_eq_one, ← QuotientGroup.mk_div, QuotientGroup.eq_one_iff] at h
  choose y hy using hy
  have hcoc : groupCohomology.IsMulCocycle₁ y := fun σ τ ↦
    IdeleGroup.unitEmbedding_injective (𝓞 L) L <| by
      rw [map_mul, ← smul_unitEmbedding, hy, hy, hy, smul_div', mul_smul, div_mul_div_cancel]
  obtain ⟨z, hz⟩ :=
    groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units y hcoc
  -- So `a / z` is an idele fixed by `Gal(L/K)`, and it has the same class as `a`.
  obtain ⟨b, hb⟩ := (mem_range_ideleExtension_iff K L
      (a := a / IdeleGroup.unitEmbedding (𝓞 L) L z)).2 fun σ ↦ by
    have h : σ • (a / IdeleGroup.unitEmbedding (𝓞 L) L z) =
        a / IdeleGroup.unitEmbedding (𝓞 L) L z := by
      rw [smul_div', smul_unitEmbedding, div_eq_div_iff_div_eq_div, ← hy, ← hz, map_div]
    rw [← coe_idele_smul, h]
  refine ⟨b, ?_⟩
  rw [ideleClassExtension_mk, hb, QuotientGroup.mk_div, div_eq_self, QuotientGroup.eq_one_iff]
  exact ⟨z, rfl⟩

/-- **If `algebraMap K L` is surjective, so that it is an isomorphism of fields, then the extension
map of idele classes `C_K → C_L` is bijective.** -/
theorem ideleClassExtension_bijective (h : Function.Surjective (algebraMap K L)) :
    Function.Bijective (ideleClassExtension K L) := by
  have : IsGalois K L :=
    IsGalois.of_algEquiv (AlgEquiv.ofBijective (Algebra.ofId K L) ⟨(algebraMap K L).injective, h⟩)
  have hσ (σ : L ≃ₐ[K] L) : σ = 1 := AlgEquiv.ext fun x ↦ by
    obtain ⟨c, rfl⟩ := h x
    exact σ.commutes c
  -- Every idele class of `L` is fixed by the trivial group `Gal(L/K)`, so it descends to `K`.
  exact ⟨ideleClassExtension_injective K L, fun c ↦
    (mem_range_ideleClassExtension_iff K L).2 fun σ ↦ by rw [hσ σ, one_smul]⟩

variable {K L} in
/-- **The extension to a Galois extension `L/K` of an idele class concentrated at one infinite
place** `v` of `K`. Let `w` be a place above `v` and let `t i` represent the left cosets of the
decomposition group of `w`. Then the extension of the class with coordinate `u` at `v` is the
product of the conjugates under `t i` of the class with coordinate `u` at `w`. -/
theorem ideleClassExtension_ofCompletion_eq_prod_smul [IsGalois K L] (v : InfinitePlace K)
    (w : InfinitePlace L) [w.LiesOver v] {ι : Type*} [Fintype ι] {H : Subgroup (L ≃ₐ[K] L)}
    (hH : H = MulAction.stabilizer _ w) (t : ι → L ≃ₐ[K] L)
    (ht : Function.Bijective fun i ↦ (t i : (L ≃ₐ[K] L) ⧸ H)) (u : v.Completionˣ) :
    ideleClassExtension K L (IdeleClassGroup.ofCompletion (𝓞 K) K v u) =
      ∏ i, t i • IdeleClassGroup.ofCompletion (𝓞 L) L w
        (Units.map (AbsoluteValue.Completion.map v.val w.val).toMonoidHom u) := by
  subst hH
  -- The places above `v` are the `t i • w`.
  let f (i : ι) : {w' : InfinitePlace L // w'.LiesOver v} :=
    ⟨t i • w, InfinitePlace.liesOver_smul v (t i) w⟩
  have ht' (g g' : L ≃ₐ[K] L) :
      (g : (L ≃ₐ[K] L) ⧸ MulAction.stabilizer _ w) = g' ↔ g • w = g' • w :=
    QuotientGroup.eq.trans (TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer w g g').symm
  have hf : Function.Bijective f := by
    refine ⟨fun i j h ↦ ht.1 ((ht' _ _).2 (congrArg Subtype.val h)), fun ⟨w', hw'⟩ ↦ ?_⟩
    obtain ⟨g, rfl⟩ := InfinitePlace.exists_smul_eq_of_comap_eq
      ((InfinitePlace.LiesOver.comap_eq w v).trans (InfinitePlace.LiesOver.comap_eq w' v).symm)
    exact (ht.2 g).imp fun i hi ↦ Subtype.ext ((ht' _ _).1 hi)
  rw [ideleClassExtension_ofCompletion, ← finprod_eq_prod_of_fintype]
  refine (finprod_eq_of_bijective f hf fun i ↦ ?_).symm
  have : (t i • w).LiesOver v := InfinitePlace.liesOver_smul v (t i) w
  rw [IdeleClassGroup.smul_ofCompletion (t i) (InfinitePlace.apply_eq_of_eq_smul (t i) rfl)]
  -- The isomorphism `L_w ≃ L_{t i • w}` that extends `t i` is the identity on `K_v`.
  refine congrArg _ (Units.ext ?_)
  have h := (InfinitePlace.completionCongr v (t i) (w := w) rfl).commutes (u : v.Completion)
  rw [← AlgEquiv.coe_toRingEquiv, InfinitePlace.toRingEquiv_completionCongr] at h
  simp only [AbsoluteValue.Completion.algebraMap_apply_of_liesOver] at h
  simpa [f] using h

end TauCeti.GlobalNumberFields
