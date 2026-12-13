/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.PointedPrestable
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Automorphism
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.ProjectiveLine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.FrobeniusEndomorphism
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Translation
public import TauCeti.Examples.AlgebraicGeometry.Curves.StableMaps.ProjectiveLine

/-!
# The relative Frobenius of the projective line: stable, rigid, with infinitesimal automorphisms

Let `k` be a field of prime characteristic `p`. The relative Frobenius `ℙ¹_k → ℙ¹_k`,
`[x₀ : x₁] ↦ [x₀ ^ p : x₁ ^ p]` (in the affine coordinate, `t ↦ t ^ p`), with no markings, is a
stable map: it is not constant, so it contracts no component. Its automorphism group is trivial:
an automorphism `σ` of `ℙ¹_k` with `F ∘ σ = F` is the identity
(`TauCeti.AlgebraicGeometry.projectiveLine.eq_id_of_comp_coordinatePower_eq`). But it is not
generically separable, and it has a nonzero infinitesimal automorphism. On the trivial first-order
deformation `ℙ¹_{k[ε]}` of the source, the translation `t ↦ t + ε`, the first-order flow of the
vector field `∂/∂t`, reduces to the identity modulo `ε`, is not the identity, and commutes with the
Frobenius, since `(t + ε) ^ p = t ^ p + ε ^ p = t ^ p`. So without generic separability, a stable
map with finite automorphism group can have nonzero infinitesimal automorphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.Examples.StableMapsFrobenius

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (k : Type u) [Field k]

/-- The coordinate power `t ↦ t ^ p` of the projective line over a field, with no markings, as a
prestable map to `ℙ¹_k` over `Spec k`. When `p` is the characteristic of `k`, this is the relative
Frobenius. -/
def coordinatePowerMap (p : ℕ) : PrestableMap (projectiveLine k ↘ Spec (.of k)) 0 where
  curve := projectiveLinePointedPrestableFamily k
  map := coordinatePower k p
  w := comp_over (coordinatePower k p) (Spec (.of k))

/-- **For `p > 0`, the coordinate power `t ↦ t ^ p` is a stable map**: it fixes `[1 : 0]` and
`[0 : 1]`, so it is not constant and contracts no component. -/
theorem isStableMap_coordinatePowerMap {p : ℕ} (hp : 0 < p) :
    (coordinatePowerMap k p).IsStableMap := by
  refine PrestableMap.isStableMap_of_iso_projectiveLine_of_not_subsingleton _ (Iso.refl _)
    (Category.id_comp _) fun h ↦ ?_
  let z : Spec (.of k) := Classical.arbitrary _
  have h0 : polynomialPoint k (RingHom.id k) 0 0 ≫ coordinatePower k p =
      polynomialPoint k (RingHom.id k) 0 0 := by
    rw [polynomialPoint_comp_coordinatePower, zero_pow hp.ne']
  have h' := h ⟨(polynomialPoint k (RingHom.id k) 0 0) z, congr($h0 z)⟩
    ⟨infinitySection k z, congr($(infinitySection_comp_coordinatePower k hp) z)⟩
  exact infinitySection_notMem_range_polynomialChartι k z
    (h' ▸ polynomialPoint_mem_range_polynomialChartι k _ 0 _ z)

/-- The structure morphism `Spec k[ε] ⟶ Spec k`. -/
abbrev dualNumberBase : Spec (.of (DualNumber k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))

/-- The identification of the source of the trivial first-order deformation of `ℙ¹_k` with
`ℙ¹_{k[ε]}`. -/
def deformationIso :
    ((projectiveLinePointedPrestableFamily k).pullback (dualNumberBase k)).total ≅
      projectiveLine (DualNumber k) :=
  (projectiveLinePointedPrestableFamily k).pullbackIsoProjectiveLine (Iso.refl _)
    (Category.id_comp _)

@[reassoc]
theorem deformationIso_hom_baseChangeProjection :
    (deformationIso k).hom ≫ baseChangeProjection k (DualNumber k) =
      Limits.pullback.fst (projectiveLinePointedPrestableFamily k).toBase (dualNumberBase k) :=
  (PointedPrestableFamily.pullbackIsoProjectiveLine_hom_baseChangeProjection ..).trans
    (Category.comp_id _)

@[reassoc]
theorem deformationIso_hom_comp :
    (deformationIso k).hom ≫ (projectiveLine (DualNumber k) ↘ Spec (.of (DualNumber k))) =
      ((projectiveLinePointedPrestableFamily k).pullback (dualNumberBase k)).toBase :=
  PointedPrestableFamily.pullbackIsoProjectiveLine_hom_comp ..

/-- The automorphism `t ↦ t + ε` of the trivial first-order deformation of `ℙ¹_k`, the
first-order flow of the vector field `∂/∂t`. -/
def translationAut : Aut ((projectiveLinePointedPrestableFamily k).pullback (dualNumberBase k)) :=
  .of <| PointedPrestableFamily.isoMk
    (deformationIso k ≪≫ translationBy (DualNumber k) DualNumber.eps ≪≫ (deformationIso k).symm)
    (by
      have h : (deformationIso k).inv ≫
          ((projectiveLinePointedPrestableFamily k).pullback (dualNumberBase k)).toBase =
            (projectiveLine (DualNumber k) ↘ Spec (.of (DualNumber k))) := by
        rw [Iso.inv_comp_eq, deformationIso_hom_comp]
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
      rw [h, translationBy_hom_over, deformationIso_hom_comp])
    fun i ↦ i.elim0

theorem translationAut_asIso_hom_hom :
    (translationAut k).asIso.hom.hom = (deformationIso k).hom ≫
      (translationBy (DualNumber k) DualNumber.eps).hom ≫ (deformationIso k).inv := by
  simp [translationAut]

/-- The translation automorphism reduces to the identity modulo `ε`. -/
theorem dualNumberDeformationι_translationAut :
    dualNumberDeformationι (projectiveLinePointedPrestableFamily k).toBase ≫
        (translationAut k).asIso.hom.hom =
      dualNumberDeformationι (projectiveLinePointedPrestableFamily k).toBase := by
  -- The source `(projectiveLinePointedPrestableFamily k).total` of `dualNumberDeformationι` is
  -- `ℙ¹_k` only by definition, so `rw` and `simp` cannot match `Category.assoc` against these
  -- composites: the reassociations below are explicit `Category.assoc` steps. The translation
  -- `t ↦ t + ε` fixes the special fibre (`h`), and `deformationIso` cancels against its inverse.
  have h := comp_translationBy_eq_self (TrivSqZeroExt.fstHom k k k).toRingHom
    (by ext; simp) DualNumber.eps (by simp)
    (dualNumberDeformationι (projectiveLinePointedPrestableFamily k).toBase ≫
      (deformationIso k).hom : projectiveLine k ⟶ _)
    ((Category.assoc _ _ _).trans <| (congrArg _ (deformationIso_hom_baseChangeProjection k)).trans
      (dualNumberDeformationι_fst _))
    ((Category.assoc _ _ _).trans <| (congrArg _ (deformationIso_hom_comp k)).trans
      (dualNumberDeformationι_snd _))
  rw [translationAut_asIso_hom_hom]
  exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (deformationIso k).inv) h).trans ((Category.assoc _ _ _).trans
      ((congrArg _ (deformationIso k).hom_inv_id).trans (Category.comp_id _)))))

/-- The translation automorphism is not the identity. -/
theorem translationAut_ne_one : translationAut k ≠ 1 := by
  intro h
  have h' := congr((deformationIso k).inv ≫ ($h).asIso.hom.hom ≫ (deformationIso k).hom)
  simp only [translationAut_asIso_hom_hom, Iso.inv_hom_id_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id] at h'
  exact translationBy_hom_ne_id _ DualNumber.eps_ne_zero (h'.trans (by simp))

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- **The translation `t ↦ t + ε` commutes with the relative Frobenius**, since
`(t + ε) ^ p = t ^ p + ε ^ p = t ^ p`. -/
theorem translationAut_comp_map :
    (translationAut k).asIso.hom.hom ≫ ((coordinatePowerMap k p).pullback (dualNumberBase k)).map =
      ((coordinatePowerMap k p).pullback (dualNumberBase k)).map := by
  have : CharP (DualNumber k) p :=
    charP_of_injective_algebraMap (algebraMap k (DualNumber k)).injective p
  have : ExpChar (DualNumber k) p := ExpChar.prime Fact.out
  have hε : (DualNumber.eps : DualNumber k) ^ p = 0 :=
    pow_eq_zero_of_le (Fact.out : p.Prime).two_le (by rw [sq, DualNumber.eps_mul_eps])
  -- The source curve of the base-changed map is
  -- `(projectiveLinePointedPrestableFamily k).pullback (dualNumberBase k)` only by definition,
  -- so the map is first restated with that source.
  obtain ⟨M, hM⟩ :
      ∃ M : ((projectiveLinePointedPrestableFamily k).pullback (dualNumberBase k)).total ⟶ _,
      M = ((coordinatePowerMap k p).pullback (dualNumberBase k)).map := ⟨_, rfl⟩
  have hfst : M ≫ Limits.pullback.fst _ _ = (deformationIso k).hom ≫
      baseChangeProjection k (DualNumber k) ≫ coordinatePower k p := by
    rw [hM, deformationIso_hom_baseChangeProjection_assoc]
    exact PrestableMap.pullback_map_fst _ _
  have hsnd : M ≫ Limits.pullback.snd _ _ =
      ((projectiveLinePointedPrestableFamily k).pullback (dualNumberBase k)).toBase :=
    hM ▸ PrestableMap.w _
  rw [← hM]
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, hfst, translationAut_asIso_hom_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← coordinatePower_comp_baseChangeProjection,
      translationBy_hom_comp_coordinatePower_assoc _ p hε]
  · rw [Category.assoc, hsnd, PointedPrestableFamily.Hom.hom_comp_toBase]

/-- The automorphism `t ↦ t + ε` of the base change of the relative Frobenius
`coordinatePowerMap k p` to `k[ε]`. -/
def coordinatePowerMapTranslationAut : Aut ((coordinatePowerMap k p).pullback (dualNumberBase k)) :=
  .of <| PrestableMap.isoMk (translationAut k).asIso (translationAut_comp_map k p)

theorem coordinatePowerMapTranslationAut_asIso_hom_curve :
    (coordinatePowerMapTranslationAut k p).asIso.hom.curve = (translationAut k).asIso.hom := by
  simp only [coordinatePowerMapTranslationAut]
  exact PrestableMap.isoMk_hom_curve _ _

/-- **The translation `t ↦ t + ε` is an infinitesimal automorphism of the relative Frobenius**:
it comes from the vector field `∂/∂t`, which is killed by precomposition with the Frobenius. It is
nontrivial by `coordinatePowerMapTranslationAut_ne_one`. -/
theorem coordinatePowerMapTranslationAut_mem_infinitesimalAut :
    coordinatePowerMapTranslationAut k p ∈ (coordinatePowerMap k p).infinitesimalAut := by
  rw [PrestableMap.mem_infinitesimalAut_iff, PrestableMap.pullbackSectionι_fstHom_specSplitEpi,
    coordinatePowerMapTranslationAut_asIso_hom_curve]
  exact dualNumberDeformationι_translationAut k

theorem coordinatePowerMapTranslationAut_ne_one : coordinatePowerMapTranslationAut k p ≠ 1 := by
  intro h
  have h' := congr(($h).asIso.hom.curve)
  rw [coordinatePowerMapTranslationAut_asIso_hom_curve] at h'
  exact translationAut_ne_one k (Aut.ext (Iso.ext h'))

/-- **The relative Frobenius of `ℙ¹_k` has trivial automorphism group**: an automorphism `σ` of
the source with `F ∘ σ = F` is the identity. -/
theorem subsingleton_aut_coordinatePowerMap : Subsingleton (Aut (coordinatePowerMap k p)) := by
  have : ExpChar k p := ExpChar.prime Fact.out
  -- Every automorphism of `F` is the identity on the source curve.
  have h (e : Aut (coordinatePowerMap k p)) : e.asIso.hom.curve.hom = 𝟙 (projectiveLine k) :=
    eq_id_of_comp_coordinatePower_eq k p _ e.asIso.hom.hom_comp_map
  exact ⟨fun e e' ↦ Aut.ext <| Iso.ext <| PrestableMap.hom_ext <|
    PointedPrestableFamily.hom_ext <| (h e).trans (h e').symm⟩

/-- **The relative Frobenius of `ℙ¹_k` is stable with trivial automorphism group, but has
nontrivial infinitesimal automorphisms.** It is not generically separable, so the vanishing of
infinitesimal automorphisms of stable maps needs generic separability. -/
example : (coordinatePowerMap k p).IsStableMap ∧ Subsingleton (Aut (coordinatePowerMap k p)) ∧
    Nontrivial (coordinatePowerMap k p).infinitesimalAut :=
  ⟨isStableMap_coordinatePowerMap k (Fact.out : p.Prime).pos,
    subsingleton_aut_coordinatePowerMap k p,
    ⟨⟨⟨_, coordinatePowerMapTranslationAut_mem_infinitesimalAut k p⟩, 1, fun h ↦
      coordinatePowerMapTranslationAut_ne_one k p congr(Subtype.val $h)⟩⟩⟩

end TauCeti.Examples.StableMapsFrobenius
