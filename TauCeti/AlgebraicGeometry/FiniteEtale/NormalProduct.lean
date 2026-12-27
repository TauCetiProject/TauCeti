/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.FiniteEtale.Equivariant
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
public import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.FiniteEtale.ComplementaryFrobenius
import TauCeti.AlgebraicGeometry.FiniteEtale.ConnectedProduct
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Connected
import TauCeti.AlgebraicGeometry.FiniteEtale.PartialFrobenius
import TauCeti.AlgebraicGeometry.Frobenius.Partial.Invariant
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Connected
import TauCeti.AlgebraicGeometry.Normalization.GenericPoints
import TauCeti.AlgebraicGeometry.RationalPoint.Geometric
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Drinfeld's lemma: splitting equivariant covers of a product with a normal scheme

Let `k` be a finite field, `X` a connected smooth `k`-scheme, `Y` an integral normal `k`-scheme, and
`P = X ×_k Y`. This file proves that every finite étale cover `T` of `P` equivariant for the partial
Frobenius `id × Frob_Y` is split by a product of covers of the factors: there are a Galois cover `U`
of `X` and a finite étale cover `V` of `Y` with `T ×_X U ≅ U ×_k V`, compatibly with the partial
Frobenius. This is the essential surjectivity part of Drinfeld's lemma for these factors. The
uniqueness of such data follows from the connectedness of the factors alone and is in
`TauCeti.AlgebraicGeometry.FiniteEtale.ConnectedProduct`.

## Proof

If one factor is the spectrum of an algebraically closed field, Drinfeld's lemma is known
(`TauCeti.FiniteEtaleScheme.isEquivalence_pullbackEquivariant_partialFrobenius`). Hence for
geometric points `a` of `X` and `c` of `Y` there are finite étale covers `V` of `Y` and `U₀` of `X`
with `T ×_X a ≅ a ×_k V` and `T ×_Y c ≅ U₀ ×_k c`. Take for `c` a geometric generic point, and for
`U` a Galois cover of `X` through which all points of `U₀` over `a` factor.

The isomorphism `ε : a ×_k V ⟶ T ×_X a` extends to a morphism `U ×_k V ⟶ T` in three steps. For
every lift `b` of `c` to `V`, the restriction of `ε` to `a ×_k b` is a point of `U₀` over `a`, by
invariance under the partial Frobenius, so it extends to `U ×_k b`. The extensions for varying `b`
agree where they meet, as equivariant morphisms are determined over one point of `X`, and descend to
the fibre of `U ×_k V` over the generic point of `Y`. As `Y` is normal and `U ×_k V` is smooth over
it, `U ×_k V` is its own normalization in this fibre, so the morphism extends to `U ×_k V`. It is
an isomorphism onto `T ×_X U` over `a`, hence everywhere.

## Main results

* `TauCeti.FiniteEtaleScheme.Equivariant.exists_isGalois_forall_exists_isPullback`: an equivariant
  cover of `X ×_k Y` is split by a Galois cover of `X` and a finite étale cover of `Y`.
* `TauCeti.FiniteEtaleScheme.Equivariant.exists_isPullback_of_isAlgClosed` and
  `TauCeti.FiniteEtaleScheme.Equivariant.exists_isPullback_fst_of_isAlgClosed`: over a geometric
  point of one factor, an equivariant cover comes from the other factor. This holds for all `X`
  and `Y`.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8, Lemma 8.11.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme.Equivariant

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}

/-- Let `U` be connected and let `σ₁`, `σ₂` be equivariant morphisms from `U ×_k B₁` and `U ×_k B₂`,
with `B₁` and `B₂` over `E`, to an equivariant cover `T`. If `σ₁` and `σ₂` agree over some nonempty
`y : A ⟶ U`, at pairs of points with the same image in `U ×_k E`, they agree at all such pairs. -/
private theorem comp_eq_comp_of_partialFrobenius (ha : Nat.card k = p ^ a) {S : Scheme.{u}}
    {φ : S ⟶ S} (T : Equivariant φ) {A E U B₁ B₂ R₁ R₂ : Scheme.{u}} [PreconnectedSpace U]
    [Nonempty A] {u : U ⟶ Spec (.of k)} {v : E ⟶ Spec (.of k)} {b₁ : B₁ ⟶ E} {b₂ : B₂ ⟶ E}
    {p₁ : R₁ ⟶ U} {q₁ : R₁ ⟶ B₁} (h₁ : IsPullback p₁ q₁ u (b₁ ≫ v))
    {p₂ : R₂ ⟶ U} {q₂ : R₂ ⟶ B₂} (h₂ : IsPullback p₂ q₂ u (b₂ ≫ v))
    {σ₁ : R₁ ⟶ T.cover.obj.left} {σ₂ : R₂ ⟶ T.cover.obj.left}
    (hσ₁ : Scheme.partialFrobenius h₁ ha ≫ σ₁ = σ₁ ≫ T.act)
    (hσ₂ : Scheme.partialFrobenius h₂ ha ≫ σ₂ = σ₂ ≫ T.act)
    (hσ : ∀ {W : Scheme.{u}} (s : W ⟶ R₁) (t : W ⟶ R₂), s ≫ p₁ = t ≫ p₂ →
      s ≫ q₁ ≫ b₁ = t ≫ q₂ ≫ b₂ → s ≫ σ₁ ≫ T.cover.obj.hom = t ≫ σ₂ ≫ T.cover.obj.hom)
    (y : A ⟶ U) (hy : ∀ {W : Scheme.{u}} (s : W ⟶ R₁) (t : W ⟶ R₂) (r : W ⟶ A),
      s ≫ p₁ = r ≫ y → t ≫ p₂ = r ≫ y → s ≫ q₁ ≫ b₁ = t ≫ q₂ ≫ b₂ → s ≫ σ₁ = t ≫ σ₂)
    {Z : Scheme.{u}} (s : Z ⟶ R₁) (t : Z ⟶ R₂) (hp : s ≫ p₁ = t ≫ p₂)
    (hq : s ≫ q₁ ≫ b₁ = t ≫ q₂ ≫ b₂) : s ≫ σ₁ = t ≫ σ₂ := by
  -- It suffices to treat the universal case, where `Z` is the product of `U` and `B₁ ×_E B₂`.
  let hQ := IsPullback.of_hasPullback u (pullback.fst b₁ b₂ ≫ b₁ ≫ v)
  let m₁ := h₁.lift (pullback.fst u (pullback.fst b₁ b₂ ≫ b₁ ≫ v))
    (pullback.snd _ _ ≫ pullback.fst b₁ b₂) (by simpa using hQ.w)
  let m₂ := h₂.lift (pullback.fst u (pullback.fst b₁ b₂ ≫ b₁ ≫ v))
    (pullback.snd _ _ ≫ pullback.snd b₁ b₂) (by simpa [pullback.condition_assoc] using hQ.w)
  have hm₁ : m₁ ≫ p₁ = pullback.fst _ _ := h₁.lift_fst ..
  have hm₁' : m₁ ≫ q₁ = pullback.snd _ _ ≫ pullback.fst _ _ := h₁.lift_snd ..
  have hm₂ : m₂ ≫ p₂ = pullback.fst _ _ := h₂.lift_fst ..
  have hm₂' : m₂ ≫ q₂ = pullback.snd _ _ ≫ pullback.snd _ _ := h₂.lift_snd ..
  have hmb : m₁ ≫ q₁ ≫ b₁ = m₂ ≫ q₂ ≫ b₂ := by
    rw [reassoc_of% hm₁', reassoc_of% hm₂', pullback.condition]
  have hm : m₁ ≫ σ₁ = m₂ ≫ σ₂ := by
    let l : Limits.pullback (y ≫ u) (pullback.fst b₁ b₂ ≫ b₁ ≫ v) ⟶
        Limits.pullback u (pullback.fst b₁ b₂ ≫ b₁ ≫ v) :=
      pullback.lift (pullback.fst _ _ ≫ y) (pullback.snd _ _) (by simp [pullback.condition])
    have hl₁ : l ≫ pullback.fst _ _ = pullback.fst _ _ ≫ y := pullback.lift_fst ..
    have hl₂ : l ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd ..
    have : Surjective (l ≫ pullback.snd _ _) := by rw [hl₂]; infer_instance
    refine T.ext_of_partialFrobenius_comp_eq_comp_act hQ ha ?_ ?_ ?_ l ?_
    · rw [Category.assoc, Category.assoc, hσ m₁ m₂ (hm₁.trans hm₂.symm) hmb]
    · rw [Scheme.partialFrobenius_naturality_assoc h₁ ha hQ
        (hm₁.trans (Category.comp_id _).symm) hm₁', hσ₁, Category.assoc]
    · rw [Scheme.partialFrobenius_naturality_assoc h₂ ha hQ
        (hm₂.trans (Category.comp_id _).symm) hm₂', hσ₂, Category.assoc]
    · simpa using hy (l ≫ m₁) (l ≫ m₂) (pullback.fst _ _) (by simp [hm₁, hl₁])
        (by simp [hm₂, hl₁]) (by simp [hmb])
  let n := hQ.lift (s ≫ p₁) (pullback.lift (s ≫ q₁) (t ≫ q₂) (by simpa using hq))
    (by simp [h₁.w])
  have hn₁ : n ≫ pullback.fst _ _ = s ≫ p₁ := hQ.lift_fst ..
  have hn₂ : n ≫ pullback.snd _ _ = pullback.lift (s ≫ q₁) (t ≫ q₂) _ := hQ.lift_snd ..
  have hs : n ≫ m₁ = s := h₁.hom_ext (by rw [Category.assoc, hm₁, hn₁])
    (by rw [Category.assoc, hm₁', reassoc_of% hn₂, pullback.lift_fst])
  have ht : n ≫ m₂ = t := h₂.hom_ext (by rw [Category.assoc, hm₂, hn₁, hp])
    (by rw [Category.assoc, hm₂', reassoc_of% hn₂, pullback.lift_snd])
  rw [← hs, ← ht, Category.assoc, Category.assoc, hm]

variable {P X Y : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Spec (.of k)}
  {g : Y ⟶ Spec (.of k)} (h : IsPullback fst snd f g) (ha : Nat.card k = p ^ a)
  (T : Equivariant (Scheme.partialFrobenius h ha))

/-- **An equivariant cover over a geometric point of the second factor.** Let `T` be a finite étale
cover of `X ×_k Y` equivariant for the partial Frobenius `id × Frob_Y`, and `c` a geometric point of
`Y`. There is a finite étale cover `U₀` of `X` with `T ×_Y c ≅ U₀ ×_k c` over `X`, compatibly with
the partial Frobenius. The isomorphism is given by the cartesian square of `δ`. -/
theorem exists_isPullback_of_isAlgClosed {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (c : Spec (.of Ω) ⟶ Y) :
    ∃ U₀ : FiniteEtaleScheme X, ∀ {R : Scheme.{u}} {pr₁ : R ⟶ U₀.obj.left} {pr₂ : R ⟶ Spec (.of Ω)}
      (hR : IsPullback pr₁ pr₂ (U₀.obj.hom ≫ f) (c ≫ g)), ∃ δ : R ⟶ T.cover.obj.left,
        δ ≫ T.cover.obj.hom ≫ fst = pr₁ ≫ U₀.obj.hom ∧
        IsPullback δ pr₂ (T.cover.obj.hom ≫ snd) c ∧
        Scheme.partialFrobenius hR ha ≫ δ = δ ≫ T.act := by
  -- the restriction of `T` to `X × Spec Ω`
  let hQ := IsPullback.of_hasPullback f (c ≫ g)
  let q : Limits.pullback f (c ≫ g) ⟶ P := h.lift (pullback.fst _ _) (pullback.snd _ _ ≫ c) (by
    rw [Category.assoc, pullback.condition])
  have hq₁ : q ≫ fst = pullback.fst _ _ := h.lift_fst _ _ _
  have hq₂ : q ≫ snd = pullback.snd _ _ ≫ c := h.lift_snd _ _ _
  have hq := Scheme.partialFrobenius_naturality h ha hQ (hq₁.trans (Category.comp_id _).symm) hq₂
  have := isEquivalence_pullbackEquivariant_partialFrobenius hQ ha
  obtain ⟨U₀, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (F := pullbackEquivariant _ (Scheme.partialFrobenius_fst hQ ha)) ((baseChange q hq).obj T)
  refine ⟨U₀, fun {R pr₁ pr₂} hR ↦ ?_⟩
  -- the isomorphism `e` on underlying schemes
  let e' : Limits.pullback U₀.obj.hom (pullback.fst f (c ≫ g)) ⟶
      Limits.pullback T.cover.obj.hom q :=
    e.hom.hom.hom.left
  have : IsIso e' := inferInstanceAs (IsIso (((forget _) ⋙ (finiteEtaleSchemeProperty _).ι ⋙
    Over.forget _).map e.hom))
  have he' : e' ≫ pullback.snd _ _ = pullback.snd _ _ := Over.w e.hom.hom.hom
  have hact : pullback.mapSnd U₀.obj.hom _ _ _ (Scheme.partialFrobenius_fst hQ ha) ≫ e' =
      e' ≫ pullback.map _ _ _ _ T.act _ _ T.act_hom.symm hq.symm := e.hom.comm
  have h' := (IsPullback.of_hasPullback U₀.obj.hom (pullback.fst f (c ≫ g))).paste_vert hQ
  let ρ := hR.isoIsPullback _ _ h'
  have hρ₁ : ρ.hom ≫ pullback.fst _ _ = pr₁ := hR.isoIsPullback_hom_fst _ _ h'
  have hρ₂ : ρ.hom ≫ pullback.snd _ _ ≫ pullback.snd _ _ = pr₂ := hR.isoIsPullback_hom_snd _ _ h'
  refine ⟨ρ.hom ≫ e' ≫ pullback.fst _ _, ?_, ?_, ?_⟩
  · simp only [Category.assoc]
    rw [pullback.condition_assoc, reassoc_of% he', hq₁, ← pullback.condition, reassoc_of% hρ₁]
  · have hsq : IsPullback q (pullback.snd _ _) snd c := .of_right
      (by rw [hq₁]; exact hQ.flip.flip) hq₂ h
    have h₁ : IsPullback (ρ.hom ≫ e') pr₂ (pullback.snd _ _ ≫ pullback.snd _ _) (𝟙 _) :=
      .of_horiz_isIso ⟨by rw [Category.assoc, reassoc_of% he', hρ₂, Category.comp_id]⟩
    simpa using h₁.paste_horiz ((IsPullback.of_hasPullback T.cover.obj.hom q).paste_vert hsq)
  · have h₁ := Scheme.partialFrobenius_naturality h' ha hR (φ := ρ.hom) (u := 𝟙 _) (v := 𝟙 _)
      (by simp [hρ₁]) (by simp [hρ₂])
    rw [Scheme.partialFrobenius_paste_vert hQ] at h₁
    simp only [Category.assoc]
    rw [reassoc_of% h₁, reassoc_of% hact, pullback.map, pullback.lift_fst]

/-- **An equivariant cover over a geometric point of the first factor.** Let `T` be a finite étale
cover of `X ×_k Y` equivariant for the partial Frobenius `id × Frob_Y`, and `c` a geometric point of
`X`. There is a finite étale cover `V` of `Y` with `T ×_X c ≅ c ×_k V` over `Y`, compatibly with the
partial Frobenius. The isomorphism is given by the cartesian square of `ε`. -/
theorem exists_isPullback_fst_of_isAlgClosed {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (c : Spec (.of Ω) ⟶ X) :
    ∃ V : FiniteEtaleScheme Y, ∀ {R : Scheme.{u}} {pr₁ : R ⟶ Spec (.of Ω)} {pr₂ : R ⟶ V.obj.left}
      (hR : IsPullback pr₁ pr₂ (c ≫ f) (V.obj.hom ≫ g)), ∃ ε : R ⟶ T.cover.obj.left,
        ε ≫ T.cover.obj.hom ≫ snd = pr₂ ≫ V.obj.hom ∧
        IsPullback ε pr₁ (T.cover.obj.hom ≫ fst) c ∧
        Scheme.partialFrobenius hR ha ≫ ε = ε ≫ T.act := by
  obtain ⟨V, hV⟩ := exists_isPullback_of_isAlgClosed h.flip ha
    ((partialFrobeniusFlipEquivalence h ha).functor.obj T) c
  refine ⟨V, fun {R pr₁ pr₂} hR ↦ ?_⟩
  obtain ⟨(ε : R ⟶ T.cover.obj.left), hε₁, hε₂, hε₃⟩ := hV hR.flip
  have hsq : ε ≫ T.cover.obj.hom ≫ fst = pr₁ ≫ c := hε₂.w
  refine ⟨ε, hε₁, hε₂, T.comp_act_eq_of_comp_complementAct_eq _ ε ?_ hε₃
    ((Scheme.partialFrobenius_comp_partialFrobenius_flip hR ha).trans
      (Scheme.qPowerFrobenius_eq_iterated ..))⟩
  rw [← Category.assoc ε]
  exact Scheme.partialFrobenius_naturality h ha hR (u := c) (v := V.obj.hom)
    (by rw [Category.assoc, hsq]) (by rw [Category.assoc]; exact hε₁)

/-- **Extension over a point of the second factor.** Let `ε` be an equivariant morphism from
`A ×_k V` to `T`, where `A` lies over `U` and `V` over `Y`. Let `b` be a point of `V` over the point
`c` of `Y`, with `T ×_Y c ≅ U₀ ×_k c`. If all morphisms `A ⟶ U₀` over `X` extend to `U`, the
restriction of `ε` to `A ×_k b` extends to an equivariant morphism `σ : U ×_k b ⟶ T`. -/
private theorem exists_comp_eq_of_isPullback {A B U V R R₀ Rm : Scheme.{u}} [ConnectedSpace B]
    {c : B ⟶ Y} {U₀ : FiniteEtaleScheme X} {pr₁ : R₀ ⟶ U₀.obj.left} {pr₂ : R₀ ⟶ B}
    (hR₀ : IsPullback pr₁ pr₂ (U₀.obj.hom ≫ f) (c ≫ g)) {δ : R₀ ⟶ T.cover.obj.left}
    (hδ₁ : δ ≫ T.cover.obj.hom ≫ fst = pr₁ ≫ U₀.obj.hom)
    (hδ₂ : IsPullback δ pr₂ (T.cover.obj.hom ≫ snd) c)
    (hδ₃ : Scheme.partialFrobenius hR₀ ha ≫ δ = δ ≫ T.act)
    {u : U ⟶ X} {y : A ⟶ U}
    (hU : ∀ w : A ⟶ U₀.obj.left, w ≫ U₀.obj.hom = y ≫ u →
      ∃ e : U ⟶ U₀.obj.left, e ≫ U₀.obj.hom = u ∧ y ≫ e = w)
    {v : V ⟶ Y} {r₁ : R ⟶ A} {r₂ : R ⟶ V} {f' : A ⟶ Spec (.of k)} (hf' : y ≫ u ≫ f = f')
    (hR : IsPullback r₁ r₂ f' (v ≫ g))
    {ε : R ⟶ T.cover.obj.left} (hε₁ : ε ≫ T.cover.obj.hom ≫ fst = r₁ ≫ y ≫ u)
    (hε₂ : ε ≫ T.cover.obj.hom ≫ snd = r₂ ≫ v)
    (hε₃ : Scheme.partialFrobenius hR ha ≫ ε = ε ≫ T.act)
    (b : B ⟶ V) (hb : b ≫ v = c) {g' : B ⟶ Spec (.of k)} (hg' : c ≫ g = g')
    {m₁ : Rm ⟶ U} {m₂ : Rm ⟶ B} (hm : IsPullback m₁ m₂ (u ≫ f) g') :
    ∃ σ : Rm ⟶ T.cover.obj.left, σ ≫ T.cover.obj.hom ≫ fst = m₁ ≫ u ∧
      σ ≫ T.cover.obj.hom ≫ snd = m₂ ≫ c ∧
      Scheme.partialFrobenius hm ha ≫ σ = σ ≫ T.act ∧
      ∀ {W : Scheme.{u}} (s : W ⟶ Rm) (z : W ⟶ R), s ≫ m₁ = z ≫ r₁ ≫ y →
        s ≫ m₂ ≫ b = z ≫ r₂ → s ≫ σ = z ≫ ε := by
  subst hg'
  obtain ⟨Ro, o₁, o₂, ho⟩ : ∃ (Ro : Scheme.{u}) (o₁ : Ro ⟶ A) (o₂ : Ro ⟶ B),
    IsPullback o₁ o₂ f' (c ≫ g) := ⟨_, _, _, .of_hasPullback _ _⟩
  let n : Ro ⟶ R := hR.lift o₁ (o₂ ≫ b) (by rw [Category.assoc, reassoc_of% hb, ho.w])
  have hn₁ : n ≫ r₁ = o₁ := hR.lift_fst _ _ _
  have hn₂ : n ≫ r₂ = o₂ ≫ b := hR.lift_snd _ _ _
  have hn₃ := Scheme.partialFrobenius_naturality_assoc hR ha ho
    (hn₁.trans (Category.comp_id _).symm) hn₂ ε
  let l := hδ₂.lift (n ≫ ε) o₂
    (by rw [Category.assoc, hε₂, reassoc_of% hn₂, hb])
  have hl₁ : l ≫ δ = n ≫ ε := hδ₂.lift_fst _ _ _
  have hl₂ : l ≫ pr₂ = o₂ := hδ₂.lift_snd _ _ _
  have hl₃ : Scheme.partialFrobenius ho ha ≫ l = l ≫ Scheme.partialFrobenius hR₀ ha := by
    apply hδ₂.hom_ext
    · rw [Category.assoc, Category.assoc, hl₁, hn₃, hδ₃, reassoc_of% hl₁, hε₃]
    · rw [Category.assoc, Category.assoc, hl₂, Scheme.partialFrobenius_snd,
        Scheme.partialFrobenius_snd, reassoc_of% hl₂]
  obtain ⟨w, ⟨hw, hw'⟩, -⟩ := Scheme.existsUnique_fst_comp_eq_of_partialFrobenius_comp_eq_self ho ha
    U₀.obj.hom (y ≫ u) (l ≫ pr₁)
    (by rw [Category.assoc, ← hδ₁, reassoc_of% hl₁, hε₁, reassoc_of% hn₁])
    (by rw [reassoc_of% hl₃, Scheme.partialFrobenius_fst])
  obtain ⟨e, he, hye⟩ := hU w hw
  let t := hR₀.lift (m₁ ≫ e) m₂ (by rw [Category.assoc, reassoc_of% he, hm.w])
  have ht₁ : t ≫ pr₁ = m₁ ≫ e := hR₀.lift_fst _ _ _
  have ht₂ : t ≫ pr₂ = m₂ := hR₀.lift_snd _ _ _
  refine ⟨t ≫ δ, ?_, ?_, ?_, fun {W} s z hs₁ hs₂ ↦ ?_⟩
  · rw [Category.assoc, hδ₁, reassoc_of% ht₁, he]
  · rw [Category.assoc, hδ₂.w, reassoc_of% ht₂]
  · rw [Scheme.partialFrobenius_naturality_assoc hR₀ ha hm ht₁
      (ht₂.trans (Category.comp_id _).symm), hδ₃, Category.assoc]
  · let o := ho.lift (z ≫ r₁) (s ≫ m₂) (by
      simp only [Category.assoc]
      rw [← hm.w, reassoc_of% hs₁, hf'])
    have ho₁ : o ≫ o₁ = z ≫ r₁ := ho.lift_fst _ _ _
    have ho₂ : o ≫ o₂ = s ≫ m₂ := ho.lift_snd _ _ _
    have h₁ : o ≫ n = z := hR.hom_ext (by rw [Category.assoc, hn₁, ho₁])
      (by rw [Category.assoc, hn₂, reassoc_of% ho₂, hs₂])
    have h₂ : s ≫ t = o ≫ l := hR₀.hom_ext
      (by rw [Category.assoc, Category.assoc, ht₁, ← hw', reassoc_of% hs₁, reassoc_of% ho₁, hye])
      (by rw [Category.assoc, Category.assoc, ht₂, hl₂, ho₂])
    rw [reassoc_of% h₂, hl₁, reassoc_of% h₁]

/-- **Descent to a fibre of `V`.** The extensions of the previous lemma for a finite, jointly
surjective family of flat points `b i` of a `V`-scheme `E`, all over the point `c` of `Y`, glue: the
restriction of `ε` to `A ×_k E` extends to an equivariant morphism `τ : U ×_k E ⟶ T`. -/
private theorem exists_comp_eq_of_isPullback_of_flat {ι : Type*} [Finite ι]
    {A B E U V R R₀ RE : Scheme.{u}} [ConnectedSpace B] [PreconnectedSpace U] [Nonempty A]
    {c : B ⟶ Y} {U₀ : FiniteEtaleScheme X} {pr₁ : R₀ ⟶ U₀.obj.left} {pr₂ : R₀ ⟶ B}
    (hR₀ : IsPullback pr₁ pr₂ (U₀.obj.hom ≫ f) (c ≫ g)) {δ : R₀ ⟶ T.cover.obj.left}
    (hδ₁ : δ ≫ T.cover.obj.hom ≫ fst = pr₁ ≫ U₀.obj.hom)
    (hδ₂ : IsPullback δ pr₂ (T.cover.obj.hom ≫ snd) c)
    (hδ₃ : Scheme.partialFrobenius hR₀ ha ≫ δ = δ ≫ T.act) {u : U ⟶ X} {y : A ⟶ U}
    (hU : ∀ w : A ⟶ U₀.obj.left, w ≫ U₀.obj.hom = y ≫ u →
      ∃ e : U ⟶ U₀.obj.left, e ≫ U₀.obj.hom = u ∧ y ≫ e = w)
    {v : V ⟶ Y} {r₁ : R ⟶ A} {r₂ : R ⟶ V} {f' : A ⟶ Spec (.of k)} (hf' : y ≫ u ≫ f = f')
    (hR : IsPullback r₁ r₂ f' (v ≫ g)) {ε : R ⟶ T.cover.obj.left}
    (hε₁ : ε ≫ T.cover.obj.hom ≫ fst = r₁ ≫ y ≫ u)
    (hε₂ : ε ≫ T.cover.obj.hom ≫ snd = r₂ ≫ v)
    (hε₃ : Scheme.partialFrobenius hR ha ≫ ε = ε ≫ T.act) {m : E ⟶ V} (b : ι → (B ⟶ E))
    [∀ i, Flat (b i)] [∀ i, QuasiCompact (b i)] (hb : ∀ x, ∃ i t, b i t = x)
    (hbc : ∀ i, b i ≫ m ≫ v = c) {e₁ : RE ⟶ U} {e₂ : RE ⟶ E}
    (hE : IsPullback e₁ e₂ (u ≫ f) (m ≫ v ≫ g)) :
    ∃ τ : RE ⟶ T.cover.obj.left, τ ≫ T.cover.obj.hom ≫ fst = e₁ ≫ u ∧
      τ ≫ T.cover.obj.hom ≫ snd = e₂ ≫ m ≫ v ∧
      Scheme.partialFrobenius hE ha ≫ τ = τ ≫ T.act ∧
      ∀ {W : Scheme.{u}} (s : W ⟶ RE) (z : W ⟶ R), s ≫ e₁ = z ≫ r₁ ≫ y →
        s ≫ e₂ ≫ m = z ≫ r₂ → s ≫ τ = z ≫ ε := by
  have hσ (i) := exists_comp_eq_of_isPullback h ha T hR₀ hδ₁ hδ₂ hδ₃ hU hf' hR hε₁ hε₂ hε₃
    (b i ≫ m) (by rw [Category.assoc, hbc]) (g' := b i ≫ m ≫ v ≫ g) (by simp [← hbc i])
    (.of_hasPullback (u ≫ f) _)
  choose σ hσ₁ hσ₂ hσ₃ hσ₄ using hσ
  let π (i) : Limits.pullback (u ≫ f) (b i ≫ m ≫ v ≫ g) ⟶ RE :=
    hE.lift (pullback.fst _ _) (pullback.snd _ _ ≫ b i) (by rw [pullback.condition, Category.assoc])
  have hπ₁ (i) : π i ≫ e₁ = pullback.fst _ _ := hE.lift_fst _ _ _
  have hπ₂ (i) : π i ≫ e₂ = pullback.snd _ _ ≫ b i := hE.lift_snd _ _ _
  have hπ (i) : IsPullback (π i) (pullback.snd _ _) e₂ (b i) :=
    .of_right (by rw [hπ₁]; exact .of_hasPullback _ _) (hπ₂ i) hE
  have := effectiveEpiFamily_of_isPullback_of_flat hb hπ
  have hglue {Z : Scheme.{u}} (i j) (s : Z ⟶ _) (t : Z ⟶ _) (hst : s ≫ π i = t ≫ π j) :
      s ≫ σ i = t ≫ σ j := by
    refine comp_eq_comp_of_partialFrobenius ha T (.of_hasPullback _ _) (.of_hasPullback _ _)
      (hσ₃ i) (hσ₃ j) (fun s t hp hq ↦ h.hom_ext ?_ ?_) y (fun s t r hs ht hq ↦ ?_) s t
      (by rw [← hπ₁, ← hπ₁, reassoc_of% hst]) (by rw [← hπ₂, ← hπ₂, reassoc_of% hst])
    · simp only [Category.assoc, hσ₁, reassoc_of% hp]
    · simpa only [Category.assoc, hσ₂, hbc] using congrArg (· ≫ m ≫ v) hq
    · -- both sides are restrictions of `ε`
      let z := hR.lift r (s ≫ pullback.snd _ _ ≫ b i ≫ m) (by
        rw [← hf', ← reassoc_of% hs, pullback.condition]
        simp only [Category.assoc])
      have hz₁ : z ≫ r₁ = r := hR.lift_fst _ _ _
      have hz₂ : z ≫ r₂ = s ≫ pullback.snd _ _ ≫ b i ≫ m := hR.lift_snd _ _ _
      rw [hσ₄ i s z (by rw [reassoc_of% hz₁, hs]) hz₂.symm,
        hσ₄ j t z (by rw [reassoc_of% hz₁, ht]) (by rw [hz₂, reassoc_of% hq])]
  have hfac := EffectiveEpiFamily.fac _ π σ hglue
  refine ⟨EffectiveEpiFamily.desc _ π σ hglue, ?_, ?_, ?_, fun {W} s z hs₁ hs₂ ↦ ?_⟩
  · exact EffectiveEpiFamily.hom_ext _ π _ _ fun i ↦ by
      rw [reassoc_of% hfac i, hσ₁, reassoc_of% hπ₁ i]
  · exact EffectiveEpiFamily.hom_ext _ π _ _ fun i ↦ by
      rw [reassoc_of% hfac i, hσ₂, reassoc_of% hπ₂ i, hbc]
  · refine EffectiveEpiFamily.hom_ext _ π _ _ fun i ↦ ?_
    rw [← Scheme.partialFrobenius_naturality_assoc hE ha (.of_hasPullback _ _)
      ((hπ₁ i).trans (Category.comp_id _).symm) (hπ₂ i), hfac, hσ₃, reassoc_of% hfac i]
  · have := effectiveEpiFamily_of_isPullback_of_flat hb fun i ↦
      .of_hasPullback (s ≫ e₂) (b i)
    refine EffectiveEpiFamily.hom_ext _ (fun i ↦ pullback.fst (s ≫ e₂) (b i)) _ _ fun i ↦ ?_
    let l := (hπ i).lift (pullback.fst (s ≫ e₂) (b i) ≫ s) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
    have hl₁ : l ≫ π i = pullback.fst _ _ ≫ s := (hπ i).lift_fst _ _ _
    have hl₂ : l ≫ pullback.snd _ _ = pullback.snd _ _ := (hπ i).lift_snd _ _ _
    rw [← reassoc_of% hl₁, hfac, hσ₄ i l (pullback.fst _ _ ≫ z)
      (by rw [← hπ₁, reassoc_of% hl₁, hs₁, Category.assoc])
      (by rw [reassoc_of% hl₂, ← pullback.condition_assoc, Category.assoc, hs₂, Category.assoc]),
      Category.assoc]

/-- **Equivariant extension from the generic fibre.** If `Y` is normal and `S = U ×_k V` is smooth
over `Y`, a morphism to `T` over `X ×_k Y`, defined on the fibres of `S` over the generic points of
`Y` and equivariant there, extends to an equivariant morphism on `S`. -/
private theorem exists_comp_eq_of_pullback_fromGenericPointScheme [IsNormalScheme Y]
    [QuasiCompact Y.fromGenericPointScheme] {U V S : Scheme.{u}} {u : U ⟶ X} {v : V ⟶ Y}
    {pr₁ : S ⟶ U} {pr₂ : S ⟶ V} (hS : IsPullback pr₁ pr₂ (u ≫ f) (v ≫ g)) [Smooth (pr₂ ≫ v)]
    {q : S ⟶ P} (hq₁ : q ≫ fst = pr₁ ≫ u) (hq₂ : q ≫ snd = pr₂ ≫ v)
    {F : Limits.pullback Y.fromGenericPointScheme (pr₂ ≫ v) ⟶
      Limits.pullback Y.fromGenericPointScheme (pr₂ ≫ v)}
    (hF : F ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Scheme.partialFrobenius hS ha)
    {τ : Limits.pullback Y.fromGenericPointScheme (pr₂ ≫ v) ⟶ T.cover.obj.left}
    (hτ : τ ≫ T.cover.obj.hom = pullback.snd _ _ ≫ q) (hFτ : F ≫ τ = τ ≫ T.act) :
    ∃ β : S ⟶ T.cover.obj.left, β ≫ T.cover.obj.hom = q ∧
      Scheme.partialFrobenius hS ha ≫ β = β ≫ T.act ∧ pullback.snd _ _ ≫ β = τ := by
  obtain ⟨β, ⟨hβ, hβτ⟩, -⟩ := Scheme.existsUnique_pullback_snd_fromGenericPointScheme_comp_eq
    (pr₂ ≫ v) T.cover.obj.hom q τ hτ
  have hq := Scheme.partialFrobenius_naturality h ha hS hq₁ hq₂
  refine ⟨β, hβ, ?_, hβτ⟩
  refine (Scheme.existsUnique_pullback_snd_fromGenericPointScheme_comp_eq
    (pr₂ ≫ v) T.cover.obj.hom (Scheme.partialFrobenius hS ha ≫ q) (τ ≫ T.act) ?_).unique
      ⟨by rw [Category.assoc, hβ], ?_⟩ ⟨?_, by rw [reassoc_of% hβτ]⟩
  · rw [Category.assoc, act_hom, reassoc_of% hτ, hq]
  · rw [← reassoc_of% hF, hβτ, hFτ]
  · rw [Category.assoc, act_hom, reassoc_of% hβ, hq]

/-- **Extension from the generic fibre, relative to `ε`.** Suppose that the restriction of
`ε : A ×_k V ⟶ T` to the fibre `A ×_k V_η` over the generic points of `Y` extends to an equivariant
morphism `U ×_k V_η ⟶ T`. If `Y` is normal, `U` is smooth over `k` and `V` is étale over `Y`, then
`ε` extends to an equivariant morphism `U ×_k V ⟶ T`. -/
private theorem exists_comp_eq_of_genericFibre [IsNormalScheme Y]
    [QuasiCompact Y.fromGenericPointScheme] {A R S U V : Scheme.{u}} {u : U ⟶ X}
    [Smooth (u ≫ f)] {y : A ⟶ U} {v : V ⟶ Y} [Etale v] {r₁ : R ⟶ A} {r₂ : R ⟶ V}
    {f' : A ⟶ Spec (.of k)} (hf' : y ≫ u ≫ f = f') (hR : IsPullback r₁ r₂ f' (v ≫ g))
    {ε : R ⟶ T.cover.obj.left} (hε₁ : ε ≫ T.cover.obj.hom ≫ fst = r₁ ≫ y ≫ u)
    (hε₂ : ε ≫ T.cover.obj.hom ≫ snd = r₂ ≫ v)
    (hτ : ∀ {RE : Scheme.{u}} {e₁ : RE ⟶ U} {e₂ : RE ⟶ Limits.pullback Y.fromGenericPointScheme v}
      (hE : IsPullback e₁ e₂ (u ≫ f) (pullback.snd Y.fromGenericPointScheme v ≫ v ≫ g)),
      ∃ τ : RE ⟶ T.cover.obj.left, τ ≫ T.cover.obj.hom ≫ fst = e₁ ≫ u ∧
        τ ≫ T.cover.obj.hom ≫ snd = e₂ ≫ pullback.snd _ _ ≫ v ∧
        Scheme.partialFrobenius hE ha ≫ τ = τ ≫ T.act ∧
        ∀ {W : Scheme.{u}} (s : W ⟶ RE) (z : W ⟶ R), s ≫ e₁ = z ≫ r₁ ≫ y →
          s ≫ e₂ ≫ pullback.snd _ _ = z ≫ r₂ → s ≫ τ = z ≫ ε)
    {pr₁ : S ⟶ U} {pr₂ : S ⟶ V} (hS : IsPullback pr₁ pr₂ (u ≫ f) (v ≫ g)) :
    ∃ β : S ⟶ T.cover.obj.left, β ≫ T.cover.obj.hom ≫ fst = pr₁ ≫ u ∧
      β ≫ T.cover.obj.hom ≫ snd = pr₂ ≫ v ∧ Scheme.partialFrobenius hS ha ≫ β = β ≫ T.act ∧
      ∀ j : R ⟶ S, j ≫ pr₁ = r₁ ≫ y → j ≫ pr₂ = r₂ → j ≫ β = ε := by
  -- the generic fibre of `S` is the product of `U` and the generic fibre of `V`
  let e₂ : Limits.pullback Y.fromGenericPointScheme (pr₂ ≫ v) ⟶
      Limits.pullback Y.fromGenericPointScheme v :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pr₂)
      (by rw [Category.assoc, pullback.condition])
  have he₂ : e₂ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pr₂ := pullback.lift_snd _ _ _
  have hE : IsPullback (pullback.snd Y.fromGenericPointScheme (pr₂ ≫ v) ≫ pr₁) e₂
      (u ≫ f) (pullback.snd _ _ ≫ v ≫ g) := by
    refine .paste_horiz (.of_bot (v₂₁ := pullback.fst _ _) (v₂₂ := v)
      (h₃₁ := Y.fromGenericPointScheme) ?_ he₂.symm (IsPullback.of_hasPullback _ _).flip) hS
    rw [pullback.lift_fst]
    exact (IsPullback.of_hasPullback _ _).flip
  obtain ⟨τ, hτ₁, hτ₂, hτ₃, hτ₄⟩ := hτ hE
  let q : S ⟶ P := h.lift (pr₁ ≫ u) (pr₂ ≫ v) (by simpa using hS.w)
  have hq₁ : q ≫ fst = pr₁ ≫ u := h.lift_fst _ _ _
  have hq₂ : q ≫ snd = pr₂ ≫ v := h.lift_snd _ _ _
  have : Smooth pr₂ := MorphismProperty.of_isPullback hS inferInstance
  obtain ⟨β, hβ, hβ', hβτ⟩ := T.exists_comp_eq_of_pullback_fromGenericPointScheme h ha hS hq₁ hq₂
    (F := Scheme.partialFrobenius hE ha) (Scheme.partialFrobenius_naturality hS ha hE
      (Category.comp_id _).symm he₂.symm) (τ := τ)
    (h.hom_ext (by simp only [Category.assoc, hτ₁, hq₁])
      (by simp only [Category.assoc, hτ₂, hq₂, reassoc_of% he₂])) hτ₃
  refine ⟨β, by rw [reassoc_of% hβ, hq₁], by rw [reassoc_of% hβ, hq₂], hβ', fun j hj₁ hj₂ ↦ ?_⟩
  -- `j ≫ β` and `ε` agree on `A ×_k V_η`, which is dense in `A ×_k V`
  let w : Limits.pullback f' (pullback.snd Y.fromGenericPointScheme v ≫ v ≫ g) ⟶ R :=
    hR.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd _ _)
      (by rw [pullback.condition, Category.assoc])
  have hw₁ : w ≫ r₁ = pullback.fst _ _ := hR.lift_fst _ _ _
  have hw₂ : w ≫ r₂ = pullback.snd _ _ ≫ pullback.snd _ _ := hR.lift_snd _ _ _
  have hw : IsDominant w := by
    have : IsDominant (pullback.snd Y.fromGenericPointScheme v) :=
      .of_isPullback_of_isOpenMap (.of_hasPullback _ _) v.isOpenMap
    have : UniversallyOpen r₂ := MorphismProperty.of_isPullback hR inferInstance
    have H : IsPullback w (pullback.snd _ _) r₂ (pullback.snd Y.fromGenericPointScheme v) :=
      .flip <| .of_bot (by rw [hw₁]; exact (IsPullback.of_hasPullback _ _).flip) hw₂.symm hR.flip
    exact .of_isPullback_of_isOpenMap H.flip r₂.isOpenMap
  refine ext_of_isDominant_of_formallyUnramified T.cover.obj.hom ?_ w ?_
  · rw [Category.assoc, hβ]
    apply h.hom_ext
    · rw [Category.assoc, Category.assoc, hq₁, reassoc_of% hj₁, hε₁]
    · rw [Category.assoc, Category.assoc, hq₂, reassoc_of% hj₂, hε₂]
  · let s := hE.lift (pullback.fst _ _ ≫ y) (pullback.snd f' _)
      (by rw [Category.assoc, hf', pullback.condition])
    have hs₁ : s ≫ pullback.snd _ _ ≫ pr₁ = pullback.fst _ _ ≫ y := hE.lift_fst _ _ _
    have hs₂ : s ≫ e₂ = pullback.snd _ _ := hE.lift_snd _ _ _
    have hsj : s ≫ pullback.snd _ _ = w ≫ j := hS.hom_ext
      (by rw [Category.assoc, Category.assoc, hs₁, hj₁, reassoc_of% hw₁])
      (by rw [Category.assoc, Category.assoc, hj₂, hw₂, ← he₂, reassoc_of% hs₂])
    rw [← reassoc_of% hsj, hβτ]
    exact hτ₄ s w (by rw [hs₁, reassoc_of% hw₁]) (by rw [reassoc_of% hs₂, hw₂])

/-- **Drinfeld's lemma: equivariant covers are split by covers of the factors.** Let `k` be a finite
field, `X` a connected smooth `k`-scheme and `Y` an integral normal `k`-scheme. For every finite
étale cover `T` of `X ×_k Y` equivariant for the partial Frobenius `id × Frob_Y` there are a Galois
cover `U` of `X` and a finite étale cover `V` of `Y` with `T ×_X U ≅ U ×_k V` over `U ×_k Y`,
compatibly with the partial Frobenius. The isomorphism is given by the cartesian square of `β : U
×_k V ⟶ T`; since `U ⟶ X` is finite étale and surjective, so is `β`. -/
theorem exists_isGalois_forall_exists_isPullback [ConnectedSpace X] [Smooth f] [IsIntegral Y]
    [IsNormalScheme Y] :
    ∃ (U : FiniteEtaleScheme X) (V : FiniteEtaleScheme Y), PreGaloisCategory.IsGalois U ∧
      ∀ {S : Scheme.{u}} {pr₁ : S ⟶ U.obj.left} {pr₂ : S ⟶ V.obj.left}
        (hS : IsPullback pr₁ pr₂ (U.obj.hom ≫ f) (V.obj.hom ≫ g)),
        ∃ β : S ⟶ T.cover.obj.left, β ≫ T.cover.obj.hom ≫ snd = pr₂ ≫ V.obj.hom ∧
          IsPullback β pr₁ (T.cover.obj.hom ≫ fst) U.obj.hom ∧
          Scheme.partialFrobenius hS ha ≫ β = β ≫ T.act := by
  -- a geometric point `x` of `X` and a geometric generic point `c` of `Y`
  obtain ⟨x₀⟩ := ‹ConnectedSpace X›.toNonempty
  let x := X.fromSpecAlgebraicClosure x₀
  obtain ⟨Ω, _, _, c', _, _, hc'⟩ := Y.exists_forall_exists_comp_eq_genericPointScheme
  let c := c' ≫ Y.fromGenericPointScheme
  have : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]
    infer_instance
  -- the covers `U₀` and `V` given by `T` over `c` and over `x`, and `U` dominating `U₀`
  obtain ⟨U₀, hU₀⟩ := exists_isPullback_of_isAlgClosed h ha T c
  obtain ⟨V, hV⟩ := exists_isPullback_fst_of_isAlgClosed h ha T x
  obtain ⟨δ, hδ₁, hδ₂, hδ₃⟩ := hU₀ (.of_hasPullback _ _)
  let hR := IsPullback.of_hasPullback (x ≫ f) (V.obj.hom ≫ g)
  obtain ⟨ε, hε₁, hε₂, hε₃⟩ := hV hR
  obtain ⟨U, y, hU, hy⟩ := exists_isGalois_bijective_comp_hom x U₀
  have : ConnectedSpace U.obj.left := (isConnected_iff_connectedSpace U).mp inferInstance
  have hyx : y.left ≫ U.obj.hom = x := Over.w y
  have hf' : y.left ≫ U.obj.hom ≫ f = x ≫ f := by rw [reassoc_of% hyx]
  have hε₂' : ε ≫ T.cover.obj.hom ≫ fst = pullback.fst _ _ ≫ y.left ≫ U.obj.hom := by
    rw [hε₂.w, hyx]
  have hU' (w : (Over.mk x).left ⟶ U₀.obj.left) (hw : w ≫ U₀.obj.hom = y.left ≫ U.obj.hom) :
      ∃ e : U.obj.left ⟶ U₀.obj.left, e ≫ U₀.obj.hom = U.obj.hom ∧ y.left ≫ e = w := by
    obtain ⟨e, he⟩ := hy.surjective (Over.homMk w (hw.trans hyx))
    exact ⟨e.hom.left, Over.w e.hom, congrArg (·.left) he⟩
  -- the lifts of `c` to the generic fibre of `V`, one through every point
  let z := pullback.fst Y.fromGenericPointScheme V.obj.hom
  choose b hbz hb using hc' z
  have : Finite ↥(Limits.pullback Y.fromGenericPointScheme V.obj.hom) :=
    Set.finite_univ_iff.mp <| Set.finite_univ.preimage' fun e _ ↦ z.finite_preimage_singleton e
  have hbf (i) : Flat (b i) :=
    MorphismProperty.of_postcomp (W := @Flat) (W' := @Unramified) _ z inferInstance
      (by rwa [hbz])
  have hbq (i) : QuasiCompact (b i) := by
    have : QuasiCompact (b i ≫ z) := by rwa [hbz]
    exact .of_comp (b i) z
  have hA : Nonempty (Over.mk x).left := inferInstanceAs (Nonempty (Spec _))
  refine ⟨U, V, hU, fun {S pr₁ pr₂} hS ↦ ?_⟩
  obtain ⟨β, hβ₁, hβ₂, hβ₃, hβ₄⟩ := exists_comp_eq_of_genericFibre h ha T hf' hR hε₂' hε₁
    (exists_comp_eq_of_isPullback_of_flat h ha T _ hδ₁ hδ₂ hδ₃ hU' hf' hR hε₂' hε₁ hε₃ b
      (fun i ↦ ⟨i, default, hb i _⟩)
      fun i ↦ by rw [← pullback.condition, reassoc_of% hbz i]) hS
  let j := hS.lift (pullback.fst (x ≫ f) (V.obj.hom ≫ g) ≫ y.left) (pullback.snd _ _)
    (by rw [Category.assoc, hf', hR.w])
  have hj₁ : j ≫ pr₁ = pullback.fst _ _ ≫ y.left := hS.lift_fst _ _ _
  have hj₂ : j ≫ pr₂ = pullback.snd _ _ := hS.lift_snd _ _ _
  exact ⟨β, hβ₂, isPullback_of_isPullback_comp h ha hS hβ₁ hβ₂ hβ₃
    (.of_right (by rw [hj₂, hf']; exact hR.flip) hj₁ hS.flip)
    (by rwa [hβ₄ j hj₁ hj₂, hyx]), hβ₃⟩

end TauCeti.FiniteEtaleScheme.Equivariant
