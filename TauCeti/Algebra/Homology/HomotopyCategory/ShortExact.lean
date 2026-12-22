/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import Mathlib.CategoryTheory.Abelian.Refinements
public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
public import TauCeti.Algebra.Homology.HomotopyCategory.ShiftSequence
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Mapping cones and short exact sequences of cochain complexes

For composable morphisms `a : X ⟶ Y` and `b : Y ⟶ Z` of cochain complexes in an abelian category,
Mathlib's triangle of mapping cones `cone a ⟶ cone (a ≫ b) ⟶ cone b ⟶ (cone a)⟦1⟧`
(`mappingConeCompTriangle a b`) is compared with the sequence of cokernels
`cokernel a ⟶ cokernel (a ≫ b) ⟶ cokernel b` through the canonical maps
`mappingCone.descShortComplex` from the mapping cones to the cokernels. When `b` is a
monomorphism, the latter sequence is short exact, and the map in cohomology induced by the third
morphism of the triangle is the connecting map of that short exact sequence
(`CochainComplex.mappingCone.shiftMap_mappingConeCompTriangle_mor₃`). This extends Mathlib's
`mappingCone.homologySequenceδ_triangleh`, which is the case `a = 0`.

The file also records a form of Mathlib's `mappingCone.quasiIso_descShortComplex` for maps out of
the mapping cone that are only known to factor through the cokernel: for a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, a map `mappingCone (X₁ ⟶ X₂) ⟶ W` vanishing on `X₁` and given on `X₂` by
`X₂ ⟶ X₃ ⟶ W` for a quasi-isomorphism `X₃ ⟶ W` is a quasi-isomorphism
(`CochainComplex.mappingCone.quasiIso_desc_of_shortExact`). This is how a three-term sequence
which is short exact only up to a quasi-isomorphism, such as a Mayer–Vietoris sequence of singular
chains, is shown to have acyclic total complex. In particular, extension by zero along an
embedding into `ComplexShape.up ℤ` carries a sequence `P₄ ⟶ P₂ ⊞ P₃ ⟶ P₁` of homological
complexes, with monomorphic first map `(f₂, -f₃)` and second map `g₂ + g₃` inducing a
quasi-isomorphism from its cokernel, to one whose Mayer–Vietoris map out of the mapping cone of
`(f₂, f₃)` is a quasi-isomorphism
(`CochainComplex.mappingCone.quasiIso_desc_extendMap_of_quasiIso_cokernelDesc`).

Finally, mapping cones carry short exact sequences to short exact sequences. For a morphism
`φ : S₁ ⟶ S₂` of short exact sequences of cochain complexes, the mapping cones of its three
components, with the maps of mapping cones induced by `S₁` and `S₂`, form a short exact sequence
(`CochainComplex.mappingCone.shortExact_mapShortComplex`): in degree `n` it is the direct sum of
the sequences of `S₁` in degree `n + 1` and of `S₂` in degree `n`. And for a natural
transformation `τ : F ⟶ G` of functors with values in cochain complexes, Mathlib's degreewise split
short exact sequences `L ⟶ cone φ ⟶ K⟦1⟧` (`CochainComplex.mappingCone.triangleRotateShortComplex`)
of the components of `τ` form the short exact sequence `G ⟶ cone τ ⟶ F⟦1⟧` of functors
(`CategoryTheory.NatTrans.shortExact_mappingConeInrShortComplex`).

The long exact cohomology sequence of `L ⟶ cone φ ⟶ K⟦1⟧` shows that the mapping cone of
`φ : K ⟶ L` is exact in degree `i` as soon as `L` is exact in degree `i` and `K` is exact in
degree `i + 1` (`CochainComplex.exactAt_mappingCone`). This is how a lower bound on the degrees in
which `K` and `L` have cohomology passes to the mapping cone, lowered by one.
More precisely, `CochainComplex.exactAt_mappingCone_iff` detects exactness from epimorphicity
and monomorphicity of the two adjacent cohomology maps (adapted from Christian Merten's
[Tau Ceti #43025](https://github.com/TauCetiProject/TauCeti/pull/43025)).

Last, the connecting map of a short exact sequence `S` of cochain complexes is induced by a
cochain map `ψ : S.X₃ ⟶ S.X₁⟦1⟧` once some section `σ` of `S.X₂ ⟶ S.X₃` in a degree `n₀` has
differential `σ' d + f ψ` there
(`CategoryTheory.ShortComplex.ShortExact.δ_eq_homologyMap_comp_shiftIso_hom_app`). This is how
the connecting map is computed for double complexes concentrated in two adjacent columns.
-/

public section

open CategoryTheory Limits HomotopyCategory

namespace CochainComplex.mappingCone

variable {C : Type*} [Category* C] [Abelian C] {X Y Z : CochainComplex C ℤ} (a : X ⟶ Y)
  (b : Y ⟶ Z) [Mono b]

/-- The map in cohomology induced by the third morphism `cone b ⟶ (cone a)⟦1⟧` of the triangle of
mapping cones of `a` and `b`, read through the canonical maps `cone a ⟶ cokernel a` and
`cone b ⟶ cokernel b` (the latter a quasi-isomorphism, as `b` is a monomorphism), is the
connecting map of the short exact sequence `cokernel a ⟶ cokernel (a ≫ b) ⟶ cokernel b`. -/
lemma shiftMap_mappingConeCompTriangle_mor₃ (n₀ n₁ : ℤ) (h : 1 + n₀ = n₁) :
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
        (mappingConeCompTriangle a b).mor₃ n₀ n₁ h ≫
      HomologicalComplex.homologyMap
        (descShortComplex (ShortComplex.cokernelSequence a)) n₁ =
    HomologicalComplex.homologyMap
        (descShortComplex (ShortComplex.cokernelSequence b)) n₀ ≫
      (TauCeti.cokernelCompSequence_shortExact a b).δ n₀ n₁
        (by simp [← h, add_comm]) := by
  -- The connecting map of the triangle of `b` alone, through `homologySequenceδ_triangleh`.
  have hb := homologySequenceδ_triangleh (TauCeti.cokernelSequence_shortExact b) n₀ n₁ (by lia)
  rw [homologySequenceδ_quotient_mapTriangle_obj] at hb
  have hb' : (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
      (triangle b).mor₃ n₀ n₁ h =
      HomologicalComplex.homologyMap (descShortComplex (ShortComplex.cokernelSequence b)) n₀ ≫
        (TauCeti.cokernelSequence_shortExact b).δ n₀ n₁ (by simp [← h, add_comm]) := by
    have h₁ := (Iso.cancel_iso_hom_left
      ((homologyFunctorFactors C (ComplexShape.up ℤ) n₀).app (mappingCone b)) _ _).1 hb
    exact (Iso.cancel_iso_inv_right _ _
      ((homologyFunctorFactors C (ComplexShape.up ℤ) n₁).app Y)).1
        (h₁.trans (Category.assoc _ _ _).symm)
  -- The naturality of connecting maps along `(Y ⟶ Z ⟶ cokernel b) ⟶ (cokernel a ⟶ … )`.
  have hnat := HomologicalComplex.HomologySequence.δ_naturality
    (TauCeti.cokernelSequenceToCokernelCompSequence a b) (TauCeti.cokernelSequence_shortExact b)
    (TauCeti.cokernelCompSequence_shortExact a b) n₀ n₁
    (by simp [← h, add_comm])
  simp only [TauCeti.cokernelSequenceToCokernelCompSequence_τ₃,
    TauCeti.cokernelSequenceToCokernelCompSequence_τ₁] at hnat
  have hnat' := hnat.trans ((congrArg (· ≫ _) (HomologicalComplex.homologyMap_id _ n₀)).trans
    (Category.id_comp _))
  -- `Functor.shiftMap_comp`, applied to the third morphism `(triangle b).mor₃ ≫ (inr a)⟦1⟧'`;
  -- `(homologyFunctor 0).shift n₁` is `homologyFunctor n₁` by `homologyFunctor_shift`.
  have hcomp : (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
      (mappingConeCompTriangle a b).mor₃ n₀ n₁ h =
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
        (triangle b).mor₃ n₀ n₁ h ≫ HomologicalComplex.homologyMap (inr a) n₁ :=
    Functor.shiftMap_comp _ _ _ _ _ _
  have e₁ : HomologicalComplex.homologyMap (inr a) n₁ ≫
      HomologicalComplex.homologyMap (descShortComplex (ShortComplex.cokernelSequence a)) n₁ =
      HomologicalComplex.homologyMap (cokernel.π a) n₁ :=
    (HomologicalComplex.homologyMap_comp _ _ n₁).symm.trans
      (congrArg (HomologicalComplex.homologyMap · n₁)
        (inr_descShortComplex (ShortComplex.cokernelSequence a)))
  rw [hcomp, hb']
  let A := HomologicalComplex.homologyMap (descShortComplex (ShortComplex.cokernelSequence b)) n₀
  let D := (TauCeti.cokernelSequence_shortExact b).δ n₀ n₁ (by simp [← h, add_comm])
  exact (Category.assoc (A ≫ D) _ _).trans <|
    (congrArg (fun t => (A ≫ D) ≫ t) e₁).trans <|
    (Category.assoc A D _).trans (congrArg (fun t => A ≫ t) hnat')

end CochainComplex.mappingCone

namespace CochainComplex.mappingCone

open HomComplex

variable {C : Type*} [Category* C] [Abelian C] {S : ShortComplex (CochainComplex C ℤ)}

/-- For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of cochain complexes and a
quasi-isomorphism `h : X₃ ⟶ W`, the map `mappingCone (X₁ ⟶ X₂) ⟶ W` which vanishes on `X₁` and is
`X₂ ⟶ X₃ ⟶ W` on `X₂` is a quasi-isomorphism: it is `descShortComplex S ≫ h`. -/
lemma quasiIso_desc_of_shortExact (hS : S.ShortExact) {W : CochainComplex C ℤ} (h : S.X₃ ⟶ W)
    [QuasiIso h] {ψ : S.X₂ ⟶ W} (hψ : S.g ≫ h = ψ)
    (eq : δ (-1) 0 (0 : Cochain S.X₁ W (-1)) = Cochain.ofHom (S.f ≫ ψ)) :
    QuasiIso (desc S.f 0 ψ eq) := by
  have := quasiIso_descShortComplex hS
  have hd : desc S.f 0 ψ eq = descShortComplex S ≫ h := by
    subst hψ
    ext n
    apply ext_from _ (n + 1) n rfl <;> simp [descShortComplex]
  rw [hd]
  infer_instance

/-- Extension by zero along `e` carries a three-term sequence `P₄ ⟶ P₂ ⊞ P₃ ⟶ P₁` of homological
complexes, with monomorphic first map `(f₂, -f₃)` and second map `g₂ + g₃` inducing a
quasi-isomorphism from its cokernel, to one whose Mayer–Vietoris map
`mappingCone (E f₂, E f₃) ⟶ E P₁`, given by `(E g₂, -E g₃)` as in
`TopCat.KPresheaf.mayerVietorisDesc`, is a quasi-isomorphism. -/
lemma quasiIso_desc_extendMap_of_quasiIso_cokernelDesc {ι : Type*} {c : ComplexShape ι}
    {P₁ P₂ P₃ P₄ : HomologicalComplex C c} (e : c.Embedding (ComplexShape.up ℤ))
    {f₂ : P₄ ⟶ P₂} {f₃ : P₄ ⟶ P₃} {g₂ : P₂ ⟶ P₁} {g₃ : P₃ ⟶ P₁} {a : P₄ ⟶ P₂ ⊞ P₃}
    {b : P₂ ⊞ P₃ ⟶ P₁} [Mono a]
    (hab : a ≫ b = 0) [QuasiIso (cokernel.desc a b hab)] (ha : a = biprod.lift f₂ (-f₃))
    (hb : b = biprod.desc g₂ g₃)
    (eq : δ (-1) 0 (0 : Cochain _ _ (-1)) = Cochain.ofHom
      (biprod.lift (HomologicalComplex.extendMap f₂ e) (HomologicalComplex.extendMap f₃ e) ≫
        biprod.desc (HomologicalComplex.extendMap g₂ e) (-HomologicalComplex.extendMap g₃ e))) :
    QuasiIso (desc (biprod.lift (HomologicalComplex.extendMap f₂ e)
      (HomologicalComplex.extendMap f₃ e)) 0
      (biprod.desc (HomologicalComplex.extendMap g₂ e) (-HomologicalComplex.extendMap g₃ e))
        eq) := by
  subst hb
  let E := e.extendFunctor C
  -- the twisted comparison `θ` carries `E a` and `E (g₂ + g₃)` to the maps of the conclusion
  let θ := E.mapBiprodNegIso P₂ P₃
  have hφ : E.map a ≫ θ.hom = biprod.lift (E.map f₂) (E.map f₃) := by
    subst ha
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp [θ, ← E.map_comp]
  have hψ : (θ.inv ≫ E.map (cokernel.π a)) ≫ E.map (cokernel.desc _ _ hab) =
      biprod.desc (E.map g₂) (-E.map g₃) := by
    rw [Category.assoc, ← E.map_comp, cokernel.π_desc, Iso.inv_comp_eq]
    simp [θ, biprod.desc_eq]
  -- so the sequence of the conclusion is short exact up to `E (cokernel a) ⟶ E P₁`
  let S := ShortComplex.mk (biprod.lift (E.map f₂) (E.map f₃)) (θ.inv ≫ E.map (cokernel.π a))
    (by rw [← hφ]; simp [← E.map_comp])
  have hS : S.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := (ShortComplex.cokernelSequence a).map E) (Iso.refl _) θ
      (Iso.refl _) ((Category.id_comp _).trans hφ.symm)
      ((θ.hom_inv_id_assoc _).trans (Category.comp_id _).symm))
    ((TauCeti.cokernelSequence_shortExact _).extend e)
  have : QuasiIso (E.map (cokernel.desc _ _ hab)) := by
    simp only [E, ComplexShape.Embedding.extendFunctor_map]
    infer_instance
  exact quasiIso_desc_of_shortExact hS _ hψ eq

end CochainComplex.mappingCone

/-! ### Short exact sequences of mapping cones -/

namespace CochainComplex.mappingCone

open HomComplex

variable {C : Type*} [Category* C]

section MapShortComplex

section Preadditive

variable [Preadditive C] [HasBinaryBiproducts C] {S₁ S₂ : ShortComplex (CochainComplex C ℤ)}
  (φ : S₁ ⟶ S₂)

/-- The mapping cones `cone φ.τ₁ ⟶ cone φ.τ₂ ⟶ cone φ.τ₃` of the components of a morphism
`φ : S₁ ⟶ S₂` of short complexes of cochain complexes, with the maps of mapping cones induced by
the maps of `S₁` and `S₂`. -/
@[expose, simps]
noncomputable def mapShortComplex : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (map φ.τ₁ φ.τ₂ S₁.f S₂.f φ.comm₁₂) (map φ.τ₂ φ.τ₃ S₁.g S₂.g φ.comm₂₃) (by
    have h₁ (p : ℤ) : S₁.f.f p ≫ S₁.g.f p = 0 := by
      rw [← HomologicalComplex.comp_f, S₁.zero, HomologicalComplex.zero_f]
    have h₂ (p : ℤ) : S₂.f.f p ≫ S₂.g.f p = 0 := by
      rw [← HomologicalComplex.comp_f, S₂.zero, HomologicalComplex.zero_f]
    ext n
    apply ext_from _ (n + 1) n rfl <;> simp [reassoc_of% h₁, reassoc_of% h₂])

end Preadditive

variable [Abelian C] {S₁ S₂ : ShortComplex (CochainComplex C ℤ)} (φ : S₁ ⟶ S₂)

/-- **Mapping cones of a morphism of short exact sequences form a short exact sequence.** In degree
`n` the sequence of mapping cones is the direct sum of the sequences of `S₁` in degree `n + 1` and
of `S₂` in degree `n`. -/
lemma shortExact_mapShortComplex (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) :
    (mapShortComplex φ).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  -- Unfold the degree `n` evaluation of `mapShortComplex φ` (by definition) to the short complex
  -- of the degree `n` components of the two maps of mapping cones, so that the hypotheses below
  -- can be stated with `map`; `dsimp only` with the `mapShortComplex` simp lemmas instead leaves a
  -- goal on which the later `simpa` normalisations of these hypotheses no longer fire.
  change (ShortComplex.mk ((map φ.τ₁ φ.τ₂ S₁.f S₂.f φ.comm₁₂).f n)
    ((map φ.τ₂ φ.τ₃ S₁.g S₂.g φ.comm₂₃).f n) _).ShortExact
  have e₁ := (HomologicalComplex.shortExact_iff_degreewise_shortExact S₁).1 h₁ (n + 1)
  have e₂ := (HomologicalComplex.shortExact_iff_degreewise_shortExact S₂).1 h₂ n
  have : Mono (S₁.f.f (n + 1)) := e₁.mono_f
  have : Mono (S₂.f.f n) := e₂.mono_f
  have : Epi (S₁.g.f (n + 1)) := e₁.epi_g
  have : Epi (S₂.g.f n) := e₂.epi_g
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x₂ (hx₂ : x₂ ≫ (map φ.τ₂ φ.τ₃ S₁.g S₂.g φ.comm₂₃).f n = 0)
    -- lift the two components of `x₂` along `S₁.f` and `S₂.f`, up to refinements
    obtain ⟨A₁, π₁, _, y₁, hy₁⟩ := e₁.exact.exact_up_to_refinements
      (x₂ ≫ (fst φ.τ₂).val.v n (n + 1) rfl) (by simpa using hx₂ =≫ (fst φ.τ₃).val.v n (n + 1) rfl)
    obtain ⟨A₂, π₂, _, y₂, hy₂⟩ := e₂.exact.exact_up_to_refinements
      (π₁ ≫ x₂ ≫ (snd φ.τ₂).v n n (add_zero n))
      (by simpa using π₁ ≫= hx₂ =≫ (snd φ.τ₃).v n n (add_zero n))
    refine ⟨A₂, π₂ ≫ π₁, inferInstance,
      π₂ ≫ y₁ ≫ (inl φ.τ₁).v (n + 1) n (by lia) + y₂ ≫ (inr φ.τ₁).f n, ?_⟩
    apply ext_to φ.τ₂ n (n + 1) rfl
    · simpa using π₂ ≫= hy₁
    · simpa using hy₂
  · rw [Preadditive.mono_iff_cancel_zero]
    intro A x (hx : x ≫ (map φ.τ₁ φ.τ₂ S₁.f S₂.f φ.comm₁₂).f n = 0)
    apply ext_to φ.τ₁ n (n + 1) rfl
    · rw [← cancel_mono (S₁.f.f (n + 1))]
      simpa using hx =≫ (fst φ.τ₂).val.v n (n + 1) rfl
    · rw [← cancel_mono (S₂.f.f n)]
      simpa using hx =≫ (snd φ.τ₂).v n n (add_zero n)
  · rw [epi_iff_surjective_up_to_refinements]
    intro A y
    -- lift the two components of `y` along `S₁.g` and `S₂.g`, up to refinements
    obtain ⟨A₁, π₁, _, a, ha⟩ := surjective_up_to_refinements_of_epi (S₁.g.f (n + 1))
      (y ≫ (fst φ.τ₃).val.v n (n + 1) rfl)
    obtain ⟨A₂, π₂, _, b, hb⟩ := surjective_up_to_refinements_of_epi (S₂.g.f n)
      (π₁ ≫ y ≫ (snd φ.τ₃).v n n (add_zero n))
    refine ⟨A₂, π₂ ≫ π₁, inferInstance,
      π₂ ≫ a ≫ (inl φ.τ₂).v (n + 1) n (by lia) + b ≫ (inr φ.τ₂).f n, ?_⟩
    apply ext_to φ.τ₃ n (n + 1) rfl
    · simpa using π₂ ≫= ha
    · simpa using hb

end MapShortComplex

end CochainComplex.mappingCone

namespace CochainComplex

open HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- The mapping cone of `φ : K ⟶ L` is exact at degree `n` if and only if `φ` induces an
epimorphism on `H^n` and a monomorphism on `H^{n+1}`. -/
theorem exactAt_mappingCone_iff {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ) :
    (mappingCone φ).ExactAt n ↔
      Epi (HomologicalComplex.homologyMap φ n) ∧
        Mono (HomologicalComplex.homologyMap φ (n + 1)) := by
  let F := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
  let T := mappingCone.triangleh φ
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished φ
  have hzero_iff : IsZero ((F.shift n).obj T.obj₃) ↔
      Epi ((F.shift n).map T.mor₁) ∧ Mono ((F.shift (n + 1)).map T.mor₁) := by
    rw [(F.homologySequence_exact₃ _ hT n (n + 1) rfl).isZero_X₂_iff,
      F.homologySequence_epi_shift_map_mor₁_iff _ hT n,
      F.homologySequence_mono_shift_map_mor₁_iff _ hT n (n + 1) rfl, and_comm]
  have hnat (k : ℤ) := HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) k
  have hzero : IsZero ((F.shift n).obj T.obj₃) ↔ (mappingCone φ).ExactAt n := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology, HomotopyCategory.shift_homologyFunctor]
    exact ((hnat n).app (mappingCone φ)).isZero_iff
  have hepi : Epi ((F.shift n).map T.mor₁) ↔ Epi (HomologicalComplex.homologyMap φ n) := by
    rw [HomotopyCategory.shift_homologyFunctor]
    exact (MorphismProperty.epimorphisms C).arrow_mk_iso_iff
      (Arrow.isoOfNatIso (hnat n) (Arrow.mk φ))
  have hmono :
      Mono ((F.shift (n + 1)).map T.mor₁) ↔ Mono (HomologicalComplex.homologyMap φ (n + 1)) := by
    rw [HomotopyCategory.shift_homologyFunctor]
    exact (MorphismProperty.monomorphisms C).arrow_mk_iso_iff
      (Arrow.isoOfNatIso (hnat (n + 1)) (Arrow.mk φ))
  rw [← hzero, hzero_iff, hepi, hmono]

/-- The mapping cone of `φ : K ⟶ L` is exact in degree `i` if `L` is exact in degree `i` and `K`
is exact in degree `j = i + 1`. -/
theorem exactAt_mappingCone {K L : CochainComplex C ℤ} (φ : K ⟶ L) {i j : ℤ} (hij : i + 1 = j)
    (hL : L.ExactAt i) (hK : K.ExactAt j) : (mappingCone φ).ExactAt i :=
  (shortExact_of_degreewise_shortExact (mappingCone.triangleRotateShortComplex φ)
    fun n ↦ (mappingCone.triangleRotateShortComplexSplitting φ n).shortExact).exactAt_X₂ i hL
    ((K.exactAt_shift_iff 1 i j (by omega)).2 hK)

end CochainComplex

namespace CategoryTheory.NatTrans

open CochainComplex

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

section Preadditive

variable [Preadditive C] [HasBinaryBiproducts C] {F G : D ⥤ CochainComplex C ℤ} (τ : F ⟶ G)

/-- For a natural transformation `τ : F ⟶ G` of functors with values in cochain complexes, the
sequence `G ⟶ cone τ ⟶ F⟦1⟧` of functors: objectwise, the rotation
`CochainComplex.mappingCone.triangleRotateShortComplex` of the mapping cone triangle, that is, the
inclusion of `G` in the mapping cone followed by the projection onto the shift of `F`. -/
@[expose, simps]
noncomputable def mappingConeInrShortComplex : ShortComplex (D ⥤ CochainComplex C ℤ) where
  X₁ := G
  X₂ := mappingConeFunctor τ
  X₃ := F ⋙ shiftFunctor _ (1 : ℤ)
  f :=
    { app X := mappingCone.inr (τ.app X)
      naturality X X' f :=
        ((mappingCone.triangleMap (τ.app X) (τ.app X') (F.map f) (G.map f)
          (τ.naturality f).symm).comm₂).symm }
  g :=
    { app X := (mappingCone.triangle (τ.app X)).mor₃
      naturality X X' f :=
        ((mappingCone.triangleMap (τ.app X) (τ.app X') (F.map f) (G.map f)
          (τ.naturality f).symm).comm₃).symm }
  zero := by
    ext X : 2
    exact (mappingCone.triangleRotateShortComplex (τ.app X)).zero

end Preadditive

variable [Abelian C] {F G : D ⥤ CochainComplex C ℤ} (τ : F ⟶ G)

/-- For a natural transformation `τ : F ⟶ G` of functors with values in cochain complexes, the
sequence `G ⟶ cone τ ⟶ F⟦1⟧` of functors is short exact: objectwise it is the degreewise split
sequence `CochainComplex.mappingCone.triangleRotateShortComplex`. -/
lemma shortExact_mappingConeInrShortComplex : (mappingConeInrShortComplex τ).ShortExact :=
  ShortComplex.shortExact_of_forall_evaluation _ fun X ↦
    HomologicalComplex.shortExact_of_degreewise_shortExact
      (mappingCone.triangleRotateShortComplex (τ.app X)) fun n ↦
        (mappingCone.triangleRotateShortComplexSplitting (τ.app X) n).shortExact

end CategoryTheory.NatTrans

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type*} [Category* C] [Abelian C] {S : ShortComplex (CochainComplex C ℤ)}
  (hS : S.ShortExact)

/-- **The connecting map from a section up to a cochain map.** Let `S` be a short exact sequence
of cochain complexes and `ψ : S.X₃ ⟶ S.X₁⟦1⟧` a cochain map. If, in degree `n₀`, some section
`σ` of `S.X₂ ⟶ S.X₃` has differential `d σ = σ' d + f ψ` for a map `σ'` in degree `n₁ = n₀ + 1`,
then the connecting map `H^{n₀}(S.X₃) ⟶ H^{n₁}(S.X₁)` is the map induced by `ψ`, followed by the
identification `H^{n₀}(S.X₁⟦1⟧) ≅ H^{n₁}(S.X₁)`. Only a section in the degree `n₀` is needed:
`σ'` is any map. -/
lemma δ_eq_homologyMap_comp_shiftIso_hom_app (ψ : S.X₃ ⟶ S.X₁⟦(1 : ℤ)⟧) (n₀ n₁ : ℤ)
    (h : n₀ + 1 = n₁) (σ : S.X₃.X n₀ ⟶ S.X₂.X n₀) (σ' : S.X₃.X n₁ ⟶ S.X₂.X n₁)
    (hσ : σ ≫ S.g.f n₀ = 𝟙 _)
    (hψ : σ ≫ S.X₂.d n₀ n₁ = S.X₃.d n₀ n₁ ≫ σ' +
      ψ.f n₀ ≫ (S.X₁.shiftFunctorObjXIso 1 n₀ n₁ (by lia)).hom ≫ S.f.f n₁) :
    hS.δ n₀ n₁ (by simpa using h) = HomologicalComplex.homologyMap ψ n₀ ≫
      ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso 1 n₀ n₁
        (by lia)).hom.app S.X₁ := by
  rw [← cancel_epi (S.X₃.homologyπ n₀)]
  have key := hS.δ_eq n₀ n₁ (by simpa using h) (S.X₃.iCycles n₀) (by simp)
    (S.X₃.iCycles n₀ ≫ σ) (by simp [hσ])
    (S.X₃.iCycles n₀ ≫ ψ.f n₀ ≫ (S.X₁.shiftFunctorObjXIso 1 n₀ n₁ (by lia)).hom)
    (by simp [hψ]) (n₁ + 1) (by simp)
  have e : S.X₃.liftCycles (S.X₃.iCycles n₀) n₁ (by simp; lia) (by simp) = 𝟙 _ := by
    rw [← cancel_mono (S.X₃.iCycles n₀)]
    simp
  rw [e, Category.id_comp] at key
  rw [key, HomologicalComplex.homologyπ_naturality_assoc,
    CochainComplex.homologyπ_homologyFunctor_shiftIso_hom_app]
  refine (congrArg (· ≫ S.X₁.homologyπ n₁) ?_).trans (Category.assoc _ _ _)
  rw [← cancel_mono (S.X₁.iCycles n₁)]
  simp

end CategoryTheory.ShortComplex.ShortExact
