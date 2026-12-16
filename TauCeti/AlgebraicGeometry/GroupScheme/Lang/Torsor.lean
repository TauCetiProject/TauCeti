/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Surjective
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.CategoryTheory.Extensive

/-!
# The finite étale Lang torsor

For a finite-type geometrically connected commutative group scheme `G` over a finite field `k`,
the Lang map `F − id` is a finite étale cover of `G`. Each rational point of `G` acts by left
translation on the cover. The fibre square of the Lang map is the disjoint union of the graphs
of these translations. This is the action used to form rank-one character sheaves from
characters of `G(k)`.

## References

* G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), §1.1.3.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace TauCeti.GroupScheme

universe u

variable (k : Type u) [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (a : ℕ)
  (ha : Nat.card k = p ^ a) (G : CommGrp (Over (Spec (CommRingCat.of k))))

/-- The fibre square of the Lang map is the disjoint union of copies of `G` indexed by its
rational points. On the summand `x` the two projections are left translation by `x` and the
identity. -/
theorem isPullback_langMap_sigmaDesc [QuasiCompact G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] :
    IsPullback (Sigma.desc fun x : 𝟙_ (Over (Spec (.of k))) ⟶ G.X ↦ (leftTranslation x).hom.left)
      (Sigma.desc fun _ : 𝟙_ (Over (Spec (.of k))) ⟶ G.X ↦ 𝟙 G.X.left)
      (langMap k a ha G).hom.hom.hom.left (langMap k a ha G).hom.hom.hom.left := by
  let A := 𝟙_ (Over (Spec (.of k))) ⟶ G.X
  let K := (langKernel k a ha G).X
  let s (x : A) : 𝟙_ (Over (Spec (.of k))) ⟶ K := langKernelLift k a ha x (by simp)
  let σ := Sigma.desc fun x : A ↦ (s x).left
  have : IsIso σ := isIso_sigmaDesc_langKernelLift k a ha G
  have : Finite A := by
    have : Finite K.left := by
      simpa only [Set.preimage_univ, Set.finite_univ_iff] using
        K.hom.finite_preimage (Set.finite_univ (α := ↥(Spec (.of k))))
    let point (x : A) := sigmaMk (fun _ : A ↦ Spec (.of k)) ⟨x, default⟩
    exact Finite.of_injective (σ ∘ point) (σ.homeomorph.injective.comp fun _ _ h ↦
      congrArg Sigma.fst ((sigmaMk _).injective h))
  have hσ : σ ≫ K.hom = Sigma.desc (fun _ : A ↦ 𝟙 (Spec (.of k))) := by
    apply Sigma.hom_ext
    intro x
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
    exact Over.w (s x)
  -- Pull back the splitting of the kernel along the structure map of `G`.
  have h := FinitaryPreExtensive.isPullback_sigmaMap_sigmaDesc_id (J := A) G.X.hom
  have h' : IsPullback (Limits.Sigma.map (fun _ : A ↦ G.X.hom) ≫ σ)
      (Sigma.desc fun _ : A ↦ 𝟙 G.X.left) K.hom G.X.hom :=
    h.of_iso (Iso.refl _) (asIso σ) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simpa using hσ.symm) (by simp)
  let e := h'.isoPullback
  let q := snd K G.X
  let t := (fst K G.X ≫ langKernelι k a ha G) * q
  have he (x : A) : Sigma.ι (fun _ : A ↦ G.X.left) x ≫ e.hom =
      (lift (toUnit G.X ≫ s x) (𝟙 G.X)).left := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, Sigma.ι_map_assoc, Sigma.ι_comp_desc]
      simp [Over.comp_left]
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd, Sigma.ι_comp_desc]
      simp
  refine ((isPullback_langMap k a ha G).map (Over.forget _)).of_iso' e (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · apply Sigma.hom_ext
    intro x
    simp only [Iso.refl_hom, Category.comp_id]
    rw [← Category.assoc, he, Sigma.ι_comp_desc]
    have ht : lift (toUnit G.X ≫ s x) (𝟙 G.X) ≫ t = (leftTranslation x).hom := by
      simp only [t, q, s, MonObj.comp_mul, ← Category.assoc, lift_fst, lift_snd,
        leftTranslation_hom, MonObj.mulLeft_def]
      rw [Category.assoc, langKernelLift_ι]
    exact congrArg Over.Hom.left ht
  · simpa only [Iso.refl_hom, Category.comp_id, Over.forget_map, Over.snd_left] using
      h'.isoPullback_hom_snd

/-- The Lang map of a finite-type geometrically connected commutative group scheme is finite.
Finiteness descends from the projection of its fibre square. -/
instance isFinite_langMap [QuasiCompact G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [GeometricallyConnected G.X.hom] : IsFinite (langMap k a ha G).hom.hom.hom.left := by
  have := surjective_langMap k a ha G
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsFinite)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    ((isPullback_langMap k a ha G).map (Over.forget _)).flip
    (by
      rw [Over.forget_map]
      exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩)
    (inferInstanceAs (IsFinite (pullback.snd (langKernel k a ha G).X.hom G.X.hom)))

section Cover

variable [QuasiCompact G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  [GeometricallyConnected G.X.hom]

/-- The Lang torsor as a finite étale scheme over the target of `F − id`. -/
noncomputable def langTorsor : FiniteEtaleScheme G.X.left :=
  FiniteEtaleScheme.ofHom (langMap k a ha G).hom.hom.hom.left

/-- The underlying object over the target is the Lang map. -/
@[simp] theorem langTorsor_obj :
    (langTorsor k a ha G).obj = Over.mk (langMap k a ha G).hom.hom.hom.left :=
  (rfl)

/-- The Lang torsor is surjective over its base. -/
instance surjective_langTorsor : Surjective (langTorsor k a ha G).obj.hom := by
  rw [langTorsor_obj]
  exact surjective_langMap k a ha G

/-- A rational point acts as a deck transformation of the Lang torsor by left translation. -/
noncomputable def langTorsorDeck (x : 𝟙_ (Over (Spec (.of k))) ⟶ G.X) :
    langTorsor k a ha G ≅ langTorsor k a ha G :=
  let L := (langMap k a ha G).hom.hom.hom
  let i := eqToIso (langTorsor_obj k a ha G)
  let e : Over.mk L.left ≅ Over.mk L.left :=
    Over.isoMk (by exact (Over.forget _).mapIso (leftTranslation x)) (by
      have hx := (exists_comp_langKernelι_iff_comp_langMap k a ha x).1
        (exists_comp_langKernelι k a ha x)
      have he : (leftTranslation x).hom ≫ L = L := by
        rw [leftTranslation_hom_comp, hx, leftTranslation_one_hom, Category.comp_id]
      exact congrArg Over.Hom.left he)
  ObjectProperty.isoMk (finiteEtaleSchemeProperty G.X.left) (i ≪≫ e ≪≫ i.symm)

/-- Under the identification of the total space with `G`, the deck transformation is left
translation. -/
@[reassoc]
theorem langTorsorDeck_hom_hom_left (x : 𝟙_ (Over (Spec (.of k))) ⟶ G.X) :
    (langTorsorDeck k a ha G x).hom.hom.left ≫
        (eqToIso (langTorsor_obj k a ha G)).hom.left =
      (eqToIso (langTorsor_obj k a ha G)).hom.left ≫ (leftTranslation x).hom.left := by
  rw [← Over.comp_left]
  simp only [langTorsorDeck, ObjectProperty.isoMk, ObjectProperty.homMk_hom, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Over.comp_left]
  rfl

/-- Translation by the identity point is the identity deck transformation. -/
@[simp] theorem langTorsorDeck_one : langTorsorDeck k a ha G 1 = Iso.refl _ := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  apply (cancel_mono (eqToIso (langTorsor_obj k a ha G)).hom.left).1
  simp only [langTorsorDeck_hom_hom_left, leftTranslation_one_hom, Iso.refl_hom,
    ObjectProperty.FullSubcategory.id_hom, Over.id_left, Category.id_comp]
  exact Category.comp_id _

/-- Translating first by `x` and then by `y` gives the deck transformation for `y * x`. -/
theorem langTorsorDeck_mul (x y : 𝟙_ (Over (Spec (.of k))) ⟶ G.X) :
    langTorsorDeck k a ha G (y * x) = langTorsorDeck k a ha G x ≪≫ langTorsorDeck k a ha G y := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  apply (cancel_mono (eqToIso (langTorsor_obj k a ha G)).hom.left).1
  simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, Over.comp_left,
    Category.assoc, langTorsorDeck_hom_hom_left, langTorsorDeck_hom_hom_left_assoc]
  rw [← Over.comp_left, leftTranslation_hom_comp_leftTranslation_hom]

end Cover

end TauCeti.GroupScheme
