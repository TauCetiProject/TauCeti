/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Autoequivalence
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Classification
public import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Automorphism
public import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Functor.Natural
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reconstruction.FusionBasis

/-!
# Autoequivalences of the model of F-symbols

Let `P` be F-symbols for the fusion rules `N` over a commutative ring `R`. A relabeling `σ` of the
simple objects and a normalized gauge `g` with `g • P.reindex σ = P` give an `R`-linear monoidal
autoequivalence of the model of `P`, which sends `simple a` to `simple (σ a)` and has a tensorator
given by `g`. This file shows that these are all the `R`-linear monoidal autoequivalences up to
monoidal natural isomorphism. For nontrivial `R` it also determines which of them are isomorphic to
the identity functor as monoidal functors.

To make "given by `g`" precise, we say that an autoequivalence `F` *realizes* the pair of `g` and
`σ` if there are isomorphisms `F (simple a) ≅ simple (σ a)` along which the image of the standard
fusion basis `φ` under `F` is the relabeling of `g⁻¹ • φ`. With the inverse of `g`, the composite
of autoequivalences realizes the product in the semidirect product
`TauCeti.FusionRules.RelabelingGaugeGroup`.

## Main definitions

* `TauCeti.FSymbols.Model.Realizes`: the relation between pairs and autoequivalences.
* `TauCeti.FSymbols.Model.autoequivalenceHom`: the homomorphism from the stabilizer of `P` to the
  group of linear monoidal autoequivalences up to monoidal natural isomorphism.

## Main results

* `TauCeti.FSymbols.Model.autoequivalenceHom_surjective`: it is surjective.
* `TauCeti.FSymbols.Model.ker_autoequivalenceHom`: over a nontrivial ring, its kernel is the group
  of coboundaries.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Section 4.14, for
  the monoidal automorphisms of the identity functor.
* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.6.1, eq. (242), p. 90, for the gauges that act trivially.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v

namespace TauCeti.FSymbols.Model

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommRing R] {N : FusionRules ι}
  {P : FSymbols R N}

/-- A linear monoidal autoequivalence `F` of the model of `P` **realizes** the pair `x` of a gauge
`g` and a relabeling `σ` if there are isomorphisms `F (simple a) ≅ simple (σ a)` along which the
image under `F` of the standard fusion basis is the relabeling of `g⁻¹ •` the standard one. -/
def Realizes (x : N.RelabelingGaugeGroup R) (F : Model P.toPreFSymbols ⥤ Model P.toPreFSymbols)
    [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear R] : Prop :=
  ∃ e : ∀ a, F.obj (simple P.toPreFSymbols a) ≅ simple P.toPreFSymbols (x.right a),
    (P.standardFusionBasis.map F).congrIso e =
      (x.left⁻¹ • P.standardFusionBasis).comap x.right

variable {x y : N.RelabelingGaugeGroup R}

section
variable {F G : Model P.toPreFSymbols ⥤ Model P.toPreFSymbols}
  [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear R]
  [G.Monoidal] [G.IsEquivalence] [G.Additive] [G.Linear R]

/-- The definition of `TauCeti.FSymbols.Model.Realizes`: `F` realizes the pair of `g` and `σ` if and
only if there are isomorphisms `F (simple a) ≅ simple (σ a)` along which the image under `F` of the
standard fusion basis is the relabeling of `g⁻¹ •` the standard one. -/
theorem realizes_iff : Realizes x F ↔
    ∃ e : ∀ a, F.obj (simple P.toPreFSymbols a) ≅ simple P.toPreFSymbols (x.right a),
      (P.standardFusionBasis.map F).congrIso e =
        (x.left⁻¹ • P.standardFusionBasis).comap x.right :=
  Iff.rfl

/-- A pair that is realized by an autoequivalence of the model of `P` fixes `P`. -/
theorem Realizes.smul_eq (h : Realizes x F) : x • P = P := by
  obtain ⟨e, he⟩ := realizes_iff.1 h
  have hP := isSplitSimpleFamily_simple (P := P.toPreFSymbols)
  have h₁ := (P.standardFusionBasis.map F).congrIso_fSymbols e (hP.map F)
    (hP.comp_equiv x.right.toEquiv)
  rw [FusionBasis.map_fSymbols _ F hP, standardFusionBasis_fSymbols] at h₁
  have h₂ := (x.left⁻¹ • P.standardFusionBasis).comap_fSymbols x.right hP
  rw [FusionBasis.smul_fSymbols, standardFusionBasis_fSymbols, ← he, h₁] at h₂
  have h₃ := congrArg (fun Q ↦ x.left • Q.reindex x.right) h₂
  rw [FusionRules.RelabelingGaugeGroup.smul_eq]
  simpa using h₃

/-- Two autoequivalences that realize the same pair are isomorphic as monoidal functors. -/
theorem Realizes.exists_iso (hF : Realizes x F) (hG : Realizes x G) :
    ∃ τ : F ≅ G, NatTrans.IsMonoidal τ.hom := by
  obtain ⟨e, he⟩ := realizes_iff.1 hF
  obtain ⟨f, hf⟩ := realizes_iff.1 hG
  refine (P.standardFusionBasis.exists_iso_isMonoidal_iff isSplitSimpleFamily_simple).2
    ⟨fun a ↦ e a ≪≫ (f a).symm, ?_⟩
  rw [← FusionBasis.congrIso_congrIso, he, ← hf, FusionBasis.congrIso_congrIso_symm]

/-- What an autoequivalence realizes depends only on its monoidal isomorphism class. -/
theorem Realizes.of_iso (hF : Realizes x F) (τ : F ≅ G) [NatTrans.IsMonoidal τ.hom] :
    Realizes x G := by
  obtain ⟨e, he⟩ := realizes_iff.1 hF
  refine realizes_iff.2 ⟨fun a ↦ (τ.app _).symm ≪≫ e a, ?_⟩
  rw [← FusionBasis.congrIso_congrIso, ← P.standardFusionBasis.congrIso_map_of_isMonoidal τ,
    FusionBasis.congrIso_congrIso_symm, he]

/-- If `F` realizes `x` and `G` realizes `y`, then `F` after `G` realizes `x * y`. -/
theorem Realizes.comp (hF : Realizes x F) (hG : Realizes y G) : Realizes (x * y) (G ⋙ F) := by
  obtain ⟨e, he⟩ := realizes_iff.1 hF
  obtain ⟨f, hf⟩ := realizes_iff.1 hG
  let φ := P.standardFusionBasis
  -- The relabeling `(x * y).right` is `y.right.trans x.right` by definition of the product of
  -- relabelings (`SemidirectProduct.mul_right`, `FusionRules.Equiv.mul_def`). Its value at `a` is
  -- `x.right (y.right a)` only up to an equation, so the objects are identified by `eqToIso`.
  refine realizes_iff.2 ⟨fun a ↦ F.mapIso (f a) ≪≫ e (y.right a) ≪≫
    eqToIso (congrArg _ (FusionRules.Equiv.trans_apply y.right x.right a).symm), ?_⟩
  have key : (φ.map (G ⋙ F)).congrIso (fun a ↦ F.mapIso (f a) ≪≫ e (y.right a)) =
      (((x * y).left⁻¹ • φ).comap (y.right.trans x.right)).congrIso fun a ↦
        eqToIso (congrArg _ (FusionRules.Equiv.trans_apply y.right x.right a)) := by
    rw [← FusionBasis.congrIso_congrIso (e := fun a ↦ F.mapIso (f a))
      (f := fun a ↦ e (y.right a)), ← FusionBasis.map_map, ← FusionBasis.map_congrIso, hf,
      FusionBasis.map_comap, ← FusionBasis.comap_congrIso, FusionBasis.map_smul,
      FusionBasis.congrIso_smul, he, ← FusionBasis.comap_comap]
    congr 1
    rw [SemidirectProduct.mul_left, mul_inv_rev, mul_smul, FusionBasis.comap_smul,
      FusionBasis.comap_smul, FusionBasis.comap_smul]
    congr 1
    simp
  have h := congrArg (fun ψ ↦ ψ.congrIso fun a ↦ (eqToIso (congrArg (simple P.toPreFSymbols)
    (FusionRules.Equiv.trans_apply y.right x.right a))).symm) key
  simp only [FusionBasis.congrIso_congrIso_symm] at h
  rw [FusionBasis.congrIso_congrIso] at h
  simp only [Iso.trans_assoc] at h
  -- This is the goal, since `(eqToIso p).symm` is `eqToIso p.symm` by definition.
  exact h

end

/-- Every pair that fixes `P` is realized by a linear monoidal autoequivalence of the model. -/
theorem exists_realizes (h : x • P = P) :
    ∃ (F : Model P.toPreFSymbols ⥤ Model P.toPreFSymbols) (_ : F.Monoidal) (_ : F.IsEquivalence)
      (_ : F.Additive) (_ : F.Linear R), Realizes x F := by
  have hP := isSplitSimpleFamily_simple (P := P.toPreFSymbols)
  obtain ⟨F, _, _, _, _, e, he⟩ := FusionBasis.exists_equivalence_map_standardFusionBasis
    ((x.left⁻¹ • P.standardFusionBasis).comap x.right) (hP.comp_equiv x.right.toEquiv) (P := P) (by
      rw [FusionBasis.comap_fSymbols _ _ hP, FusionBasis.smul_fSymbols,
        standardFusionBasis_fSymbols]
      nth_rw 1 [← h]
      rw [FusionRules.RelabelingGaugeGroup.smul_eq, inv_smul_smul, reindex_symm_reindex])
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance,
    realizes_iff.2 ⟨e, he⟩⟩

section
variable (F : Model P.toPreFSymbols ⥤ Model P.toPreFSymbols)
  [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear R]

/-- Every linear monoidal autoequivalence of the model realizes some pair. -/
theorem _root_.CategoryTheory.Functor.exists_relabelingGaugeGroup_realizes :
    ∃ x : N.RelabelingGaugeGroup R, Realizes x F := by
  let φ := P.standardFusionBasis
  cases subsingleton_or_nontrivial R
  · refine ⟨1, realizes_iff.2 ⟨fun a ↦ ⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, ?_⟩⟩
    exact FusionBasis.ext (Iso.ext (Subsingleton.elim _ _)) (funext fun a ↦ funext fun b ↦
      funext fun c ↦ Module.Basis.eq_of_apply_eq fun i ↦ Subsingleton.elim _ _)
  obtain ⟨σ, -, hσ, -⟩ := exists_eq_smul_reindex F
  let e (a : ι) := (hσ a).some
  -- Up to automorphisms of the simple objects, the image of `φ` is a gauge transform of
  -- `φ.comap σ`.
  obtain ⟨u, g, hg⟩ := ((φ.map F).congrIso e).exists_congrIso_eq_smul (φ.comap σ)
  refine ⟨⟨(FusionRules.gaugeGroup.reindex σ g)⁻¹, σ⟩, realizes_iff.2 ⟨fun a ↦ e a ≪≫ u a, ?_⟩⟩
  rw [← FusionBasis.congrIso_congrIso, inv_inv, FusionBasis.comap_smul]
  refine hg.trans ?_
  simp [φ]

end

/-- Over a nontrivial ring, the identity functor realizes exactly the pairs of a coboundary and the
identity relabeling. -/
theorem realizes_id_iff [Nontrivial R] :
    Realizes (P := P) x (𝟭 _) ↔ ∃ η : (Pi.evalMonoidHom (fun _ : ι ↦ Rˣ) N.unit).ker,
      SemidirectProduct.inl (FusionRules.gaugeGroup.coboundary η) = x := by
  have hP := isSplitSimpleFamily_simple (P := P.toPreFSymbols)
  let φ := P.standardFusionBasis
  -- For the identity relabeling, compare with the standard fusion basis itself.
  have key (g : N.gaugeGroup R) : Realizes (P := P) ⟨g, .refl N⟩ (𝟭 _) ↔
      ∃ e : ∀ a, simple P.toPreFSymbols a ≅ simple P.toPreFSymbols a,
        φ.congrIso e = g⁻¹ • φ := by
    let t (a : ι) := eqToIso (congrArg (simple P.toPreFSymbols)
      (FusionRules.Equiv.refl_apply (N := N) a).symm)
    -- In both directions, `(𝟭 _).obj X` is `X` by definition.
    constructor
    · intro h
      obtain ⟨e, he⟩ := realizes_iff.1 h
      have he' : φ.congrIso e = (g⁻¹ • φ).congrIso t :=
        (congrArg (·.congrIso e) φ.map_id).symm.trans (he.trans (FusionBasis.comap_refl _))
      refine ⟨fun a ↦ e a ≪≫ (t a).symm, ?_⟩
      rw [← φ.congrIso_congrIso, he', FusionBasis.congrIso_congrIso_symm]
    · rintro ⟨e, he⟩
      refine realizes_iff.2 ⟨fun a ↦ e a ≪≫ t a, ?_⟩
      rw [φ.map_id]
      refine (φ.congrIso_congrIso e t).symm.trans ?_
      rw [he]
      exact (FusionBasis.comap_refl _).symm
  obtain ⟨g, σ⟩ := x
  constructor
  · intro h
    obtain ⟨e, -⟩ := realizes_iff.1 h
    -- `e a` is an isomorphism `simple a ≅ simple (σ a)`, since `(𝟭 _).obj X` is `X` by definition.
    obtain rfl : σ = .refl N := FusionRules.Equiv.ext fun a ↦
      (hP.eq_of_iso (e a)).symm.trans (FusionRules.Equiv.refl_apply a).symm
    obtain ⟨η, hη⟩ := (φ.exists_congrIso_eq_smul_iff _).1 ((key g).1 h)
    refine ⟨η⁻¹, ?_⟩
    rw [map_inv, hη, inv_inv]
    exact SemidirectProduct.ext (SemidirectProduct.left_inl _)
      ((SemidirectProduct.right_inl _).trans FusionRules.Equiv.one_def)
  · rintro ⟨η, hη⟩
    obtain rfl : FusionRules.gaugeGroup.coboundary η = g :=
      (SemidirectProduct.left_inl _).symm.trans (congrArg SemidirectProduct.left hη)
    obtain rfl : .refl N = σ := FusionRules.Equiv.one_def.symm.trans
      ((SemidirectProduct.right_inl _).symm.trans (congrArg SemidirectProduct.right hη))
    exact (key _).2 ((φ.exists_congrIso_eq_smul_iff _).2 ⟨η⁻¹, map_inv _ _⟩)

section Hom

variable (P)

private theorem exists_mk_realizes (x : MulAction.stabilizer (N.RelabelingGaugeGroup R) P) :
    ∃ y : MonoidalAutoequivalenceClass.linearSubgroup (Model P.toPreFSymbols) R,
      ∃ (F : Model P.toPreFSymbols ⥤ Model P.toPreFSymbols) (_ : F.Monoidal) (_ : F.IsEquivalence)
        (_ : F.Additive) (_ : F.Linear R), Realizes x.val F ∧
          MonoidalAutoequivalenceClass.mk F = y.val := by
  obtain ⟨F, _, _, _, _, h⟩ := exists_realizes (MulAction.mem_stabilizer_iff.1 x.property)
  exact ⟨⟨.mk F, (MonoidalAutoequivalenceClass.mk_mem_linearSubgroup_iff F).2
    ⟨inferInstance, inferInstance⟩⟩,
    F, inferInstance, inferInstance, inferInstance, inferInstance, h, rfl⟩

/-- The class of a linear monoidal autoequivalence that realizes `x`. -/
private def realizationClass (x : MulAction.stabilizer (N.RelabelingGaugeGroup R) P) :
    MonoidalAutoequivalenceClass.linearSubgroup (Model P.toPreFSymbols) R :=
  (exists_mk_realizes P x).choose

private theorem realizes_iff_mk_eq (x : MulAction.stabilizer (N.RelabelingGaugeGroup R) P)
    (F : Model P.toPreFSymbols ⥤ Model P.toPreFSymbols)
    [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear R] :
    Realizes x.val F ↔ MonoidalAutoequivalenceClass.mk F = (realizationClass P x).val := by
  obtain ⟨G, _, _, _, _, hG, hG'⟩ := (exists_mk_realizes P x).choose_spec
  rw [realizationClass, ← hG', MonoidalAutoequivalenceClass.mk_eq_mk_iff]
  exact ⟨fun hF ↦ hF.exists_iso hG, fun ⟨τ, _⟩ ↦ hG.of_iso τ.symm⟩

/-- **Relabelings and gauges as autoequivalences.** The homomorphism from the stabilizer of `P` in
the group of relabelings and gauges to the group of linear monoidal autoequivalences of the model
up to monoidal natural isomorphism. It sends a pair to the class of the autoequivalences that
realize it (`TauCeti.FSymbols.Model.mk_eq_autoequivalenceHom_iff`). -/
def autoequivalenceHom : MulAction.stabilizer (N.RelabelingGaugeGroup R) P →*
    MonoidalAutoequivalenceClass.linearSubgroup (Model P.toPreFSymbols) R :=
  MonoidHom.mk' (realizationClass P) fun x y ↦ Subtype.ext <| by
    obtain ⟨F, _, _, _, _, hF⟩ := exists_realizes (MulAction.mem_stabilizer_iff.1 x.property)
    obtain ⟨G, _, _, _, _, hG⟩ := exists_realizes (MulAction.mem_stabilizer_iff.1 y.property)
    rw [Subgroup.coe_mul, ← (realizes_iff_mk_eq P x F).1 hF, ← (realizes_iff_mk_eq P y G).1 hG,
      ← MonoidalAutoequivalenceClass.mk_comp]
    exact ((realizes_iff_mk_eq P (x * y) (G ⋙ F)).1 (hF.comp hG)).symm

/-- The class of `F` is the image of `x` if and only if `F` realizes `x`. -/
theorem mk_eq_autoequivalenceHom_iff (x : MulAction.stabilizer (N.RelabelingGaugeGroup R) P)
    (F : Model P.toPreFSymbols ⥤ Model P.toPreFSymbols)
    [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear R] :
    MonoidalAutoequivalenceClass.mk F = (autoequivalenceHom P x).val ↔ Realizes x.val F :=
  (realizes_iff_mk_eq P x F).symm

/-- **Every linear monoidal autoequivalence of the model comes from a relabeling and a gauge** that
fix `P`, up to monoidal natural isomorphism. -/
theorem autoequivalenceHom_surjective : Function.Surjective (autoequivalenceHom P) := by
  rintro ⟨y, hy⟩
  obtain ⟨F, _, _, ⟨_, _⟩, rfl⟩ := MonoidalAutoequivalenceClass.mem_linearSubgroup_iff.1 hy
  obtain ⟨x, hx⟩ := F.exists_relabelingGaugeGroup_realizes
  exact ⟨⟨x, MulAction.mem_stabilizer_iff.2 hx.smul_eq⟩,
    Subtype.ext ((mk_eq_autoequivalenceHom_iff P _ F).2 hx).symm⟩

/-- Over a nontrivial ring, a pair is in the kernel if and only if it consists of a coboundary and
the identity relabeling. -/
theorem mem_ker_autoequivalenceHom_iff [Nontrivial R]
    (x : MulAction.stabilizer (N.RelabelingGaugeGroup R) P) :
    x ∈ (autoequivalenceHom P).ker ↔ ∃ η : (Pi.evalMonoidHom (fun _ : ι ↦ Rˣ) N.unit).ker,
      SemidirectProduct.inl (FusionRules.gaugeGroup.coboundary η) = x.val := by
  rw [← realizes_id_iff (P := P), ← mk_eq_autoequivalenceHom_iff,
    MonoidalAutoequivalenceClass.mk_id, MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one,
    eq_comm]

/-- **The kernel of `autoequivalenceHom` is the group of coboundaries**, over a nontrivial ring. -/
theorem ker_autoequivalenceHom [Nontrivial R] :
    (autoequivalenceHom P).ker =
      ((SemidirectProduct.inl.comp FusionRules.gaugeGroup.coboundary).range :
        Subgroup (N.RelabelingGaugeGroup R)).subgroupOf (MulAction.stabilizer _ P) := by
  ext x
  rw [mem_ker_autoequivalenceHom_iff, Subgroup.mem_subgroupOf, MonoidHom.mem_range]
  simp only [MonoidHom.comp_apply]

end Hom

end TauCeti.FSymbols.Model
