/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.CorestrictionLocalization
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
import TauCeti.FieldTheory.Normal.Embeddings

/-!
# Local invariants of classes concentrated at one place

Let `K` be a number field and let `L` be a number field with a `K`-embedding `ι : L → Kˢ`. The
embedding reads the ideles of `L` in the ideles of `Kˢ` (`ideleCoeffOfAlgHom ι`). This file
computes the local invariants of a class of `H²(U, I_{Kˢ})` represented by a cocycle whose values
are ideles of `L` that are `1` outside one finite place `w`.

Let `w` lie above the place `v` of `K` and let the embedding `τ : Kˢ → K_vˢ` extend, on `L`, an
embedding `τ'` of `L_w`. The coordinate along `τ` of such an idele is its component at `w`, read
through `τ'`. Its coordinate along any embedding that reads another place of `L` is `1`. The
conjugate `τ ∘ s` reads `w` only for `s` in the double coset `φ_τ(G_{K_v}) · 1 · G_L`. So the Mackey
formula for the corestriction from `U ⊇ G_L` to `G_K` has at most one nonzero term, and the sum of
the local invariants of the class is the invariant of its localization along `τ`
(`ideleSumLocalInv_eq_subgroupInvMap`).

## Main definitions

All in the namespace `TauCeti.ClassFieldTheory`:

* `ideleCoeffOfAlgHom ι`: the ideles of `L` as ideles of `Kˢ`, along `ι : L →ₐ[K] Kˢ`.

## Main results

* `ideleCoeffOfAlgHom_eq`: `ideleCoeffOfAlgHom ι` is computed on any finite subextension of `Kˢ`
  identified with `L` by `ι`.
* `smul_ideleCoeffOfAlgHom`: it is Galois equivariant.
* `toMul_ideleCoeffComponent_ideleCoeffOfAlgHom`: the coordinate along `τ` of an idele of `L` is its
  component at `w`.
* `ideleCoeffComponent_ofAdicCompletion_eq_zero`: the coordinates of an idele concentrated at `w`
  vanish along the embeddings that do not read `w`.
* `doubleCoset_mk_eq_mk_one`: embeddings through one place of `L` lie in one double coset.
* `ideleSumLocalInv_eq_subgroupInvMap`: the sum of the local invariants of a class concentrated at
  one place.

## References

* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VII, §§7 and 11.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain _root_.NumberField ContCohomology GlobalNumberFields
open scoped AdicCompletionExtension AdeleGaloisAction

variable {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] [Algebra K L]

/-! ### The ideles of an embedded number field -/

/-- **The ideles of a number field `L` as ideles of `Kˢ`**, along a `K`-embedding `ι : L → Kˢ`: an
idele of `L` is transported to the image of `ι` and read in the ideles of `Kˢ`. -/
def ideleCoeffOfAlgHom (ι : L →ₐ[K] SeparableClosure K) :
    Additive (IdeleGroup (𝓞 L) L) →+ IdeleCoeff K :=
  haveI : NumberField ι.fieldRange := .of_ringEquiv _ _ ι.equivFieldRange.toRingEquiv
  (ideleCoeffOfIntermediateField K ι.fieldRange).comp
    (Units.map (adeleEquiv L ι.fieldRange ι.equivFieldRange.toRingEquiv).toMonoidHom).toAdditive

/-- `ideleCoeffOfAlgHom ι` may be computed on any finite subextension `E` of `Kˢ/K` with an
isomorphism `e : L ≃ₐ[K] E` that is given by `ι`. -/
theorem ideleCoeffOfAlgHom_eq (ι : L →ₐ[K] SeparableClosure K)
    {E : IntermediateField K (SeparableClosure K)} [NumberField E] (e : L ≃ₐ[K] E)
    (he : ∀ x, (e x : SeparableClosure K) = ι x) (a : IdeleGroup (𝓞 L) L) :
    ideleCoeffOfAlgHom ι (.ofMul a) = ideleCoeffOfIntermediateField K E
      (.ofMul (Units.map (adeleEquiv L E e.toRingEquiv).toMonoidHom a)) := by
  obtain rfl : ι.fieldRange = E := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨e.symm ⟨y, hy⟩, ?_⟩⟩
    · rintro ⟨x, rfl⟩
      exact he x ▸ (e x).property
    · exact (he _).symm.trans (by rw [AlgEquiv.apply_symm_apply])
  obtain rfl : ι.equivFieldRange = e := AlgEquiv.ext fun x ↦ Subtype.ext (he x).symm
  rfl

/-- On a finite subextension `E` of `Kˢ/K` with its inclusion, `ideleCoeffOfAlgHom` is
`ideleCoeffOfIntermediateField`. -/
@[simp]
theorem ideleCoeffOfAlgHom_val (E : IntermediateField K (SeparableClosure K)) [NumberField E] :
    ideleCoeffOfAlgHom E.val = ideleCoeffOfIntermediateField K E := by
  refine AddMonoidHom.ext fun a ↦ (ideleCoeffOfAlgHom_eq E.val AlgEquiv.refl (fun _ ↦ rfl)
    a.toMul).trans (congrArg (ideleCoeffOfIntermediateField K E) ?_)
  exact Additive.toMul.injective (Units.ext
    (DFunLike.congr_fun (adeleEquiv_refl (K := E)) (a.toMul : AdeleRing (𝓞 E) E)))

/-- **The Galois action on the ideles of `L`**: if `g ∈ G_K` restricts to `σ` along `ι`, then `g`
acts on the ideles of `L`, read in the ideles of `Kˢ`, as `σ` does. -/
theorem smul_ideleCoeffOfAlgHom (ι : L →ₐ[K] SeparableClosure K) (g : AbsoluteGaloisGroup K)
    (σ : L ≃ₐ[K] L) (hσ : ∀ x, ι (σ x) = g (ι x)) (a : IdeleGroup (𝓞 L) L) :
    g • ideleCoeffOfAlgHom ι (.ofMul a) = ideleCoeffOfAlgHom ι (.ofMul (σ • a)) := by
  have : NumberField ι.fieldRange := .of_ringEquiv _ _ ι.equivFieldRange.toRingEquiv
  have he (x : L) : (ι.equivFieldRange x : SeparableClosure K) = ι x := rfl
  rw [ideleCoeffOfAlgHom_eq ι _ he, ideleCoeffOfAlgHom_eq ι _ he,
    smul_ideleCoeffOfIntermediateField g (ι.equivFieldRange.autCongr σ).toRingEquiv,
    idele_smul_eq_unitsMap_adeleEquiv]
  · refine congrArg (fun c ↦ ideleCoeffOfIntermediateField K ι.fieldRange (.ofMul c))
      (Units.ext ?_)
    -- Both sides transport `a` along `ι ∘ σ`.
    have h₁ := DFunLike.congr_fun (adeleEquiv_trans L ι.fieldRange ι.fieldRange
      ι.equivFieldRange.toRingEquiv (ι.equivFieldRange.autCongr σ).toRingEquiv) (a : AdeleRing _ L)
    have h₂ := DFunLike.congr_fun (adeleEquiv_trans L L ι.fieldRange σ.toRingEquiv
      ι.equivFieldRange.toRingEquiv) (a : AdeleRing _ L)
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    congr 2
    ext x
    simp [AlgEquiv.autCongr_apply]
  · intro x
    obtain ⟨y, rfl⟩ := ι.equivFieldRange.surjective x
    simpa [AlgEquiv.autCongr_apply] using hσ y

/-- The coordinate along `τ : Kˢ → K_vˢ` of an idele of `L`, if `τ ∘ ι` extends to an embedding
`τ'` of the completion `L_w` at a place `w` above `v`: it is the component at `w`, read through
`τ'`. -/
theorem toMul_ideleCoeffComponent_ideleCoeffOfAlgHom (ι : L →ₐ[K] SeparableClosure K)
    {v : HeightOneSpectrum (𝓞 K)} (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    (τ' : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K))
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (hτ : ∀ x : L, τ (ι x) = τ' (algebraMap L (w.adicCompletion L) x)) (a : IdeleGroup (𝓞 L) L) :
    (ideleCoeffComponent τ (ideleCoeffOfAlgHom ι (.ofMul a))).toMul =
      Units.map (τ' : w.adicCompletion L →* SeparableClosure (v.adicCompletion K))
        (w.ideleFiniteCoord a) := by
  have : NumberField ι.fieldRange := .of_ringEquiv _ _ ι.equivFieldRange.toRingEquiv
  refine Units.ext ?_
  rw [ideleCoeffOfAlgHom_eq ι ι.equivFieldRange fun _ ↦ rfl,
    toMul_ideleCoeffComponent_ideleCoeffOfIntermediateField]
  -- The map `K_v ⊗[K] L → K_vˢ`, `a ⊗ x ↦ a τ(ι x)`, is `τ'` after projecting to the factor `L_w`.
  have h : (Algebra.TensorProduct.lift (Algebra.ofId _ _)
      (τ.comp (IsScalarTower.toAlgHom K ι.fieldRange (SeparableClosure K)))
        (fun _ _ ↦ .all _ _)).comp (Algebra.TensorProduct.map (AlgHom.id (v.adicCompletion K)
          (v.adicCompletion K)) (ι.equivFieldRange : L →ₐ[K] ι.fieldRange)) =
      τ'.comp ((Pi.evalAlgHom _ _ ⟨w, inferInstance⟩).comp
        (v.adicCompletionSemilocalEquiv K (𝓞 L) L).toAlgHom) := by
    refine Algebra.TensorProduct.ext' fun b x ↦ ?_
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, IsScalarTower.coe_toAlgHom',
      AlgEquiv.coe_toAlgHom, HeightOneSpectrum.adicCompletionSemilocalEquiv_tmul,
      Pi.evalAlgHom_apply, map_mul, AlgHom.commutes, ← hτ]
    rfl
  have h' := DFunLike.congr_fun h (finiteAdeleSemilocalHom L v (a : AdeleRing (𝓞 L) L).2)
  simp only [AlgHom.comp_apply, ← finiteAdeleSemilocalHom_finiteAdeleEquiv] at h'
  refine Eq.trans ?_ (h'.trans ?_)
  · exact congrArg (fun y ↦ Algebra.TensorProduct.lift (Algebra.ofId _ _)
      (τ.comp (IsScalarTower.toAlgHom K ι.fieldRange (SeparableClosure K))) (fun _ _ ↦ .all _ _)
        (finiteAdeleSemilocalHom ι.fieldRange v y))
      (adeleEquiv_snd L ι.fieldRange ι.equivFieldRange.toRingEquiv (a : AdeleRing (𝓞 L) L))
  · rw [Units.coe_map, MonoidHom.coe_ofClass, HeightOneSpectrum.coe_ideleFiniteCoord]
    simp only [AlgEquiv.coe_toAlgHom, semilocalEquiv_finiteAdeleSemilocalHom, Pi.evalAlgHom_apply]

/-! ### Ideles concentrated at one place -/

section Concentrated

variable (ι : L →ₐ[K] SeparableClosure K) (w : HeightOneSpectrum (𝓞 L)) (b : (w.adicCompletion L)ˣ)

/-- The coordinate along `τ` of the idele of `L` concentrated at `w` is its component there, if
`τ ∘ ι` extends to an embedding `τ'` of the completion `L_w`. -/
theorem ideleCoeffComponent_ofAdicCompletion_self {v : HeightOneSpectrum (𝓞 K)}
    [w.asIdeal.LiesOver v.asIdeal]
    (τ' : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K))
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (hτ : ∀ x : L, τ (ι x) = τ' (algebraMap L (w.adicCompletion L) x)) :
    ideleCoeffComponent τ (ideleCoeffOfAlgHom ι (.ofMul (IdeleGroup.ofAdicCompletion (𝓞 L) L w b)))
      = .ofMul (Units.map
        (τ' : w.adicCompletion L →* SeparableClosure (v.adicCompletion K)) b) := by
  refine Additive.toMul.injective
    ((toMul_ideleCoeffComponent_ideleCoeffOfAlgHom ι w τ' τ hτ _).trans ?_)
  rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self, toMul_ofMul]

/-- The coordinate along `τ` of the idele of `L` concentrated at `w` vanishes unless `τ ∘ ι`
extends to an embedding of the completion `L_w`. -/
theorem ideleCoeffComponent_ofAdicCompletion_eq_zero {v : HeightOneSpectrum (𝓞 K)}
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (h : ∀ [w.asIdeal.LiesOver v.asIdeal]
      (τ' : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)),
      ¬ ∀ x : L, τ (ι x) = τ' (algebraMap L (w.adicCompletion L) x)) :
    ideleCoeffComponent τ (ideleCoeffOfAlgHom ι
      (.ofMul (IdeleGroup.ofAdicCompletion (𝓞 L) L w b))) = 0 := by
  -- The type ascription reads `τ'` with the ring structure of `K_vˢ` used in the statement.
  obtain ⟨w', _, τ', hτ⟩ : ∃ (w' : HeightOneSpectrum (𝓞 L)) (_ : w'.asIdeal.LiesOver v.asIdeal)
      (τ' : w'.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)),
      ∀ x : L, τ (ι x) = τ' (algebraMap L (w'.adicCompletion L) x) :=
    exists_algHom_adicCompletion_eq L v (τ.comp ι)
  by_cases hw : w' = w
  · subst hw
    exact absurd hτ (h τ')
  · exact Additive.toMul.injective
      ((toMul_ideleCoeffComponent_ideleCoeffOfAlgHom ι w' τ' τ hτ _).trans
        ((congrArg _ (HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w' hw b)).trans
          (map_one _)))

/-- At the infinite places, the coordinates of an idele of `L` concentrated at a finite place
vanish. -/
theorem ideleCoeffInfiniteComponent_ofAdicCompletion {u : InfinitePlace K}
    (τ : SeparableClosure K →ₐ[K] SeparableClosure u.Completion) :
    ideleCoeffInfiniteComponent τ (ideleCoeffOfAlgHom ι
      (.ofMul (IdeleGroup.ofAdicCompletion (𝓞 L) L w b))) = 0 := by
  have : NumberField ι.fieldRange := .of_ringEquiv _ _ ι.equivFieldRange.toRingEquiv
  -- The infinite part of `IdeleGroup.ofAdicCompletion` is `1` by definition.
  have h1 : ((IdeleGroup.ofAdicCompletion (𝓞 L) L w b : IdeleGroup (𝓞 L) L) :
      AdeleRing (𝓞 L) L).1 = 1 := rfl
  have h2 := (adeleEquiv_fst L ι.fieldRange ι.equivFieldRange.toRingEquiv
    (IdeleGroup.ofAdicCompletion (𝓞 L) L w b : AdeleRing (𝓞 L) L)).trans
      ((congrArg _ h1).trans (map_one _))
  rw [ideleCoeffOfAlgHom_eq ι ι.equivFieldRange fun _ ↦ rfl]
  refine Additive.toMul.injective (Units.ext
    ((toMul_ideleCoeffInfiniteComponent_ideleCoeffOfIntermediateField τ ι.fieldRange _).trans
      ((congrArg (fun y ↦ Algebra.TensorProduct.lift (Algebra.ofId _ _)
        (τ.comp (IsScalarTower.toAlgHom K ι.fieldRange (SeparableClosure K))) (fun _ _ ↦ .all _ _)
          (infiniteAdeleSemilocalHom ι.fieldRange u y)) h2).trans ?_)))
  simp only [map_one, toMul_zero, Units.val_one]

end Concentrated

/-- **Embeddings through one place of `L` lie in one double coset.** If `τ ∘ ι` and `τ ∘ s ∘ ι` both
extend to embeddings of the same completion `L_w`, then `s` lies in the double coset
`φ_τ(G_{K_v}) · 1 · G_L`: the two embeddings of `L_w` differ by some `g ∈ G_{K_v}`, and `s` agrees
with `φ_τ(g)` on `ι(L)`. -/
theorem doubleCoset_mk_eq_mk_one (ι : L →ₐ[K] SeparableClosure K)
    (w : HeightOneSpectrum (𝓞 L))
    {v : HeightOneSpectrum (𝓞 K)} [w.asIdeal.LiesOver v.asIdeal]
    (τ' τ'₁ : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K))
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (hτ : ∀ x : L, τ (ι x) = τ' (algebraMap L (w.adicCompletion L) x)) (s : AbsoluteGaloisGroup K)
    (hs : ∀ x : L, τ.comp (s : SeparableClosure K →ₐ[K] SeparableClosure K) (ι x) =
      τ'₁ (algebraMap L (w.adicCompletion L) x)) {U : Subgroup (AbsoluteGaloisGroup K)}
    (hU : ι.fieldRange.fixingSubgroup ≤ U) :
    DoubleCoset.mk (absoluteGaloisGroupMap τ :
        AbsoluteGaloisGroup (v.adicCompletion K) →* AbsoluteGaloisGroup K).range U s =
      DoubleCoset.mk _ _ 1 := by
  -- An automorphism `g₀` of `K_vˢ` with `g₀ ∘ τ' = τ'₁`.
  let g₀ : AbsoluteGaloisGroup (v.adicCompletion K) :=
    (τ'.equivFieldRange.symm.trans τ'₁.equivFieldRange).liftNormal _
  have hg₀ (y : w.adicCompletion L) : g₀ (τ' y) = τ'₁ y :=
    AlgHom.liftNormal_equivFieldRange_apply τ' τ'₁ y
  have hmem : (absoluteGaloisGroupMap τ g₀)⁻¹ * s ∈ ι.fieldRange.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x, rfl⟩
    have h' : τ (s (ι x)) = τ (absoluteGaloisGroupMap τ g₀ (ι x)) := by
      rw [absoluteGaloisGroupMap_commutes]
      have h1 := hs x
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1
      rw [h1, ← hg₀]
      exact congrArg g₀ (hτ x).symm
    -- The value of `ι` is written through its underlying ring homomorphism in `AlgHom.fieldRange`.
    exact (congrArg _ (τ.injective h')).trans (AlgEquiv.symm_apply_apply _ _)
  rw [eq_comm, DoubleCoset.eq]
  exact ⟨_, ⟨g₀, rfl⟩, _, hU hmem, by rw [mul_one]; exact (mul_inv_cancel_left _ _).symm⟩

/-! ### Layer classes concentrated at one place -/

/-- **The sum of the local invariants of a class concentrated at one place.** Let `L` be a number
field with an embedding `ι : L → Kˢ`, let `w` be a place of `L` above `v`, and let `τ : Kˢ → K_vˢ`
extend, on `L`, an embedding of the completion `L_w`. Let `y` be a class of a layer `V ◁ U` with
`G_L ≤ U`, whose inflation to `U` is represented by a cocycle `z` whose values are ideles of `L`
that are `1` outside `w`. Then the sum of the local invariants of `y` is the invariant of the
localization of `z` along `τ`. -/
theorem ideleSumLocalInv_eq_subgroupInvMap (M : NormalLayer (AbsoluteGaloisGroup K))
    (ι : L →ₐ[K] SeparableClosure K) (hι : ι.fieldRange.fixingSubgroup ≤ M.ground.toSubgroup)
    {v : HeightOneSpectrum (𝓞 K)} (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    (τ' : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K))
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (hτ : ∀ x : L, τ (ι x) = τ' (algebraMap L (w.adicCompletion L) x))
    (z : Z2 M.ground.toSubgroup (IdeleCoeff K))
    (hz : ∀ p, ∃ b : (w.adicCompletion L)ˣ,
      (z : M.ground.toSubgroup × M.ground.toSubgroup → IdeleCoeff K) p =
      ideleCoeffOfAlgHom ι (.ofMul (IdeleGroup.ofAdicCompletion (𝓞 L) L w b)))
    (y : M.H (ideleFormation K) 2)
    (hy : M.explicitInfl2 (ideleCoeffEquivIdeleFormation K)
      (ideleCoeffEquivIdeleFormation_smul K) y = (z : H2 M.ground.toSubgroup (IdeleCoeff K))) :
    ideleSumLocalInv K M y =
      subgroupInvMap (v.adicCompletion K)
        (M.ground.toSubgroup.comap (absoluteGaloisGroupMap τ :
          AbsoluteGaloisGroup (v.adicCompletion K) →* AbsoluteGaloisGroup K))
        (M.ground.isOpen.preimage (absoluteGaloisGroupMap τ).continuous)
        (explicitMap2 M.ground.toSubgroup (IdeleCoeff K) _ (UnitsCoeff (v.adicCompletion K))
          ((absoluteGaloisGroupMap τ).subgroupComap M.ground.toSubgroup) (ideleCoeffComponent τ)
          continuous_of_discreteTopology (fun y m ↦
            ContinuousMonoidHom.subgroupComap_smul _ _ y m ▸ ideleCoeffComponent_smul _ y.val m)
          (z : H2 M.ground.toSubgroup (IdeleCoeff K))) := by
  refine ideleSumLocalInv_eq_subgroupInvMap_of_eq_zero M τ _ (fun v' hv' τ₁ ↦ ?_)
    (fun u τ₁ ↦ ?_) (fun s hs ↦ ?_) y hy
  · -- Away from `v`: the place `w` lies over `v`.
    refine explicitMap2_mk_eq_zero _ _ _ _ _ _ _ _ z fun p ↦ ?_
    obtain ⟨b, hb⟩ := hz p
    rw [hb]
    refine ideleCoeffComponent_ofAdicCompletion_eq_zero ι w b _ fun _ _ ↦ hv' ?_
    exact HeightOneSpectrum.ext ((Ideal.LiesOver.over (P := w.asIdeal) (p := v'.asIdeal)).trans
      (Ideal.LiesOver.over (P := w.asIdeal) (p := v.asIdeal)).symm)
  · refine explicitMap2_mk_eq_zero _ _ _ _ _ _ _ _ z fun p ↦ ?_
    obtain ⟨b, hb⟩ := hz p
    rw [hb]
    exact ideleCoeffInfiniteComponent_ofAdicCompletion ι w b _
  · -- At `v`, away from the double coset of `1`, the embedding `τ ∘ s` reads another place of `L`.
    refine explicitMap2_mk_eq_zero _ _ _ _ _ _ _ _ z fun p ↦ ?_
    obtain ⟨b, hb⟩ := hz p
    rw [hb]
    exact ideleCoeffComponent_ofAdicCompletion_eq_zero ι w b _ fun τ'₁ hτ'₁ ↦
      hs (doubleCoset_mk_eq_mk_one ι w τ' τ'₁ τ hτ s hτ'₁ hι)

end TauCeti.ClassFieldTheory
