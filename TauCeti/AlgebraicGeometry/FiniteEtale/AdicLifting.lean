/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Sections
public import TauCeti.RingTheory.Etale.HartogsLifting
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.PuncturedSpectrum.Sections

/-!
# Lifting morphisms into covers of a punctured spectrum along adic thickenings

Let `A` be a Noetherian local ring of depth at least two, `U` its punctured spectrum and `V` a
finite étale cover of `U`. Let `T` be a scheme over `U` and `i : T₀ ⟶ T` a morphism such that
`Γ(T, 𝒪) → Γ(T₀, 𝒪)` is surjective with kernel `J`, the ring `Γ(T, 𝒪)` is `J`-adically complete,
and the images of a pair `a, b` of the maximal ideal of `A` form a weakly regular sequence on every
`Γ(T, 𝒪) ⧸ J ^ (n + 1)`. Then every morphism `T₀ ⟶ V` over `U` extends uniquely along `i` to a
morphism `T ⟶ V` over `U`.

For `T = W` a second finite étale cover of `U` and `T₀ = W ×_U U₀` its base change along some
`κ : U₀ ⟶ U`, this says that base change along `κ` is bijective on morphisms `W ⟶ V`. The case in
view is the hypersurface section: `A` is complete along an element `f` of the maximal ideal, `W`
is the restriction to `U` of a finite étale scheme over `Spec A`, and `U₀` is the punctured
spectrum of `A ⧸ (f)`, with `J = f Γ(W, 𝒪)`. Once the hypotheses on `Γ(W, 𝒪)` are checked there,
this supplies the full-faithfulness step of the local Lefschetz extension theorem (Stacks, Lemma
58.20.7 (0BLM)) for such `A`. Stacks shows that restriction from `U` to the hypersurface section is
fully faithful (Stacks, Lemma 58.19.7 (0BLJ)) by local cohomology and formal functions; the lifting
here is an elementary substitute on morphisms out of restrictions of finite étale schemes over
`Spec A`.

The scheme `V` is affine over the quasi-affine `U`, and `Γ(U, 𝒪) = A` as `A` has depth at least
two, so a morphism `T ⟶ V` over `U` is the same as an `A`-algebra map `Γ(V, 𝒪) → Γ(T, 𝒪)`
(`AlgebraicGeometry.ext_of_isQuasiAffine`,
`AlgebraicGeometry.Scheme.Hom.exists_comp_eq_and_appTop_eq`).
The localizations of `Γ(V, 𝒪)` at elements of the maximal ideal are formally étale over `A`
(`TauCeti.IsLocalRing.formallyEtale_away_sections_puncturedSpectrum`), so such maps lift uniquely
along `Γ(T, 𝒪) → Γ(T₀, 𝒪)` by `AlgHom.existsUnique_lift_of_isAdicComplete`.

## Main results

* `TauCeti.IsLocalRing.existsUnique_lift_of_isAdicComplete`: unique extension of morphisms into
  `V` along `i : T₀ ⟶ T`.
* `TauCeti.IsLocalRing.pullback_map_bijective_of_isAdicComplete`: base change of finite étale
  covers of `U` along `κ : U₀ ⟶ U` is bijective on morphisms out of `W`.

## References

* [The Stacks Project, Lemma 58.20.7](https://stacks.math.columbia.edu/tag/0BLM), the local
  Lefschetz extension theorem, and
  [Lemma 58.19.7](https://stacks.math.columbia.edu/tag/0BLJ).
* The algebraic lifting `Ideal.existsUnique_lift_of_isAdicComplete` comes from T. Dupuy,
  T. Tucker and Z. Wang, [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization)
  at commit `9a20b3f351446d64e6015d704198bc71c7002008` (Apache-2.0), where it is applied to the
  complete case of 0BLM in `lean/Pcf/Stacks/Purity/HypersurfaceLiftingComplete.lean`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing RingTheory.Sequence

universe u

namespace TauCeti.IsLocalRing

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- **Lifting morphisms into a cover of the punctured spectrum along an adic thickening.** Let
`A` be a Noetherian local ring of depth at least two, `V` a finite étale cover of its punctured
spectrum `U`, `t : T ⟶ U` a scheme over `U` and `i : T₀ ⟶ T` a morphism such that
`Γ(T, 𝒪) → Γ(T₀, 𝒪)` is surjective with kernel `J` and `Γ(T, 𝒪)` is `J`-adically complete. If
the images of some `a, b` in the maximal ideal of `A` form a weakly regular sequence on every
`Γ(T, 𝒪) ⧸ J ^ (n + 1)`, then every morphism `T₀ ⟶ V` over `U` extends uniquely along `i` to a
morphism `T ⟶ V` over `U`. -/
theorem existsUnique_lift_of_isAdicComplete (hdepth : 2 ≤ depth (ModuleCat.of A A))
    (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme) {T T₀ : Scheme.{u}}
    (t : T ⟶ (puncturedSpectrum A).toScheme) (i : T₀ ⟶ T) (J : Ideal Γ(T, ⊤))
    [IsAdicComplete J Γ(T, ⊤)] (hi : Function.Surjective i.appTop)
    (hJ : RingHom.ker i.appTop.hom = J) {a b : A} (ha : a ∈ maximalIdeal A)
    (hb : b ∈ maximalIdeal A)
    (hab : ∀ n, IsWeaklyRegular (Γ(T, ⊤) ⧸ J ^ (n + 1))
      [(t ≫ (puncturedSpectrum A).ι).appTop ((Scheme.ΓSpecIso (.of A)).inv a),
        (t ≫ (puncturedSpectrum A).ι).appTop ((Scheme.ΓSpecIso (.of A)).inv b)])
    (g₀ : T₀ ⟶ V.obj.left) (hg₀ : g₀ ≫ V.obj.hom = i ≫ t) :
    ∃! g : T ⟶ V.obj.left, g ≫ V.obj.hom = t ∧ i ≫ g = g₀ := by
  let ι := (puncturedSpectrum A).ι
  let C := Γ(V.obj.left, ⊤)
  -- The `A`-algebra structures on `Γ(V, 𝒪)`, `Γ(T, 𝒪)` and `Γ(T₀, 𝒪)` induced by the maps to
  -- `Spec A`.
  let φ : CommRingCat.of A ⟶ C := (Scheme.ΓSpecIso (.of A)).inv ≫ (V.obj.hom ≫ ι).appTop
  let τ : CommRingCat.of A ⟶ Γ(T, ⊤) := (Scheme.ΓSpecIso (.of A)).inv ≫ (t ≫ ι).appTop
  let : Algebra A C := φ.hom.toAlgebra
  let : Algebra A Γ(T, ⊤) := τ.hom.toAlgebra
  let : Algebra A Γ(T₀, ⊤) := (τ ≫ i.appTop).hom.toAlgebra
  have := formallyEtale_away_sections_puncturedSpectrum hdepth V ha
  have := formallyEtale_away_sections_puncturedSpectrum hdepth V hb
  -- `V` is affine over the quasi-affine `U`, so morphisms into `V` are determined by their maps
  -- on global sections.
  have : V.obj.left.IsQuasiAffine := .of_isAffineHom V.obj.hom
  -- A morphism `g : S ⟶ V` over `s : S ⟶ U` is compatible with the maps from `A`.
  have hcomm {S : Scheme.{u}} (s : S ⟶ (puncturedSpectrum A).toScheme) (g : S ⟶ V.obj.left)
      (hg : g ≫ V.obj.hom = s) :
      φ ≫ g.appTop = (Scheme.ΓSpecIso (.of A)).inv ≫ (s ≫ ι).appTop := by
    simp only [φ, ← hg, Category.assoc, Scheme.Hom.comp_appTop]
  -- The `A`-algebra maps induced by `i`, by `g₀` and by a morphism `g : T ⟶ V` over `U`.
  have hτ : φ ≫ g₀.appTop = τ ≫ i.appTop := by
    rw [hcomm (i ≫ t) g₀ hg₀]
    simp only [τ, Category.assoc, Scheme.Hom.comp_appTop]
  let q : Γ(T, ⊤) →ₐ[A] Γ(T₀, ⊤) := { i.appTop.hom with commutes' _ := rfl }
  let g₀' : C →ₐ[A] Γ(T₀, ⊤) := { g₀.appTop.hom with commutes' x := congr($(hτ).hom x) }
  let algHomOf (g : T ⟶ V.obj.left) (hg : g ≫ V.obj.hom = t) : C →ₐ[A] Γ(T, ⊤) :=
    { g.appTop.hom with commutes' x := congr($(hcomm t g hg).hom x) }
  -- A morphism `g : T ⟶ V` over `U` extends `g₀` exactly when its `A`-algebra map lifts `g₀'`.
  have hext (g : T ⟶ V.obj.left) (hg : g ≫ V.obj.hom = t) :
      i ≫ g = g₀ ↔ q.comp (algHomOf g hg) = g₀' := by
    refine ⟨fun h ↦ AlgHom.ext fun x ↦ congr($(h).appTop.hom x), fun h ↦ ?_⟩
    refine ext_of_isQuasiAffine ?_
    rw [Scheme.Hom.comp_appTop]
    ext x
    exact congr($h x)
  -- `q` is `i.appTop` viewed as an `A`-algebra map, so it has the same kernel.
  have hq : RingHom.ker (q : Γ(T, ⊤) →+* Γ(T₀, ⊤)) = J := hJ
  have : IsAdicComplete (RingHom.ker (q : Γ(T, ⊤) →+* Γ(T₀, ⊤))) Γ(T, ⊤) :=
    hq ▸ inferInstance
  obtain ⟨G, hG, hGuniq⟩ := AlgHom.existsUnique_lift_of_isAdicComplete q hi (fun n ↦ by
    rw [hq]
    exact (isWeaklyRegular_map_algebraMap_iff Γ(T, ⊤) _ [a, b]).mp (hab n)) g₀'
  -- The morphism `T ⟶ V` over `U` inducing `G`.
  have := isIso_appTop_ι_puncturedSpectrum A hdepth
  obtain ⟨g, hg, hgG⟩ := V.obj.hom.exists_comp_eq_and_appTop_eq t
    (CommRingCat.ofHom G.toRingHom) <| by
      rw [← cancel_epi ((Scheme.ΓSpecIso (.of A)).inv ≫ ι.appTop)]
      simp only [Category.assoc, ← Scheme.Hom.comp_appTop_assoc, ← Scheme.Hom.comp_appTop]
      ext x
      exact G.commutes x
  have hgG' : algHomOf g hg = G := AlgHom.ext fun x ↦ congr($(hgG).hom x)
  refine ⟨g, ⟨hg, (hext g hg).mpr (hgG' ▸ hG)⟩, fun g' ⟨hg', hig'⟩ ↦ ?_⟩
  -- Any other lift induces an `A`-algebra map lifting `g₀'`, which is therefore `G`.
  refine ext_of_isQuasiAffine ?_
  rw [hgG]
  ext x
  exact congr($(hGuniq _ ((hext g' hg').mp hig')) x)

/-- **Base change of morphisms into a cover of the punctured spectrum along an adic thickening.**
Let `A` be a Noetherian local ring of depth at least two, `W` and `V` finite étale covers of its
punctured spectrum `U` and `κ : U₀ ⟶ U` a morphism such that restriction of global sections from
`W` to `W ×_U U₀` is surjective with kernel `J`, and `Γ(W, 𝒪)` is `J`-adically complete. If the
images of some `a, b` in the maximal ideal of `A` form a weakly regular sequence on every
`Γ(W, 𝒪) ⧸ J ^ (n + 1)`, then base change along `κ` is a bijection from morphisms `W ⟶ V` to
morphisms `W ×_U U₀ ⟶ V ×_U U₀`. -/
theorem pullback_map_bijective_of_isAdicComplete (hdepth : 2 ≤ depth (ModuleCat.of A A))
    {U₀ : Scheme.{u}} (κ : U₀ ⟶ (puncturedSpectrum A).toScheme)
    {W V : FiniteEtaleScheme (puncturedSpectrum A).toScheme} (J : Ideal Γ(W.obj.left, ⊤))
    [IsAdicComplete J Γ(W.obj.left, ⊤)]
    (hi : Function.Surjective (pullback.fst W.obj.hom κ).appTop)
    (hJ : RingHom.ker (pullback.fst W.obj.hom κ).appTop.hom = J) {a b : A}
    (ha : a ∈ maximalIdeal A) (hb : b ∈ maximalIdeal A)
    (hab : ∀ n, IsWeaklyRegular (Γ(W.obj.left, ⊤) ⧸ J ^ (n + 1))
      [(W.obj.hom ≫ (puncturedSpectrum A).ι).appTop ((Scheme.ΓSpecIso (.of A)).inv a),
        (W.obj.hom ≫ (puncturedSpectrum A).ι).appTop ((Scheme.ΓSpecIso (.of A)).inv b)]) :
    Function.Bijective (fun g : W ⟶ V ↦ (FiniteEtaleScheme.pullback κ).map g) := by
  have hlift (g₀ : pullback W.obj.hom κ ⟶ V.obj.left)
      (hg₀ : g₀ ≫ V.obj.hom = pullback.fst W.obj.hom κ ≫ W.obj.hom) :=
    existsUnique_lift_of_isAdicComplete hdepth V W.obj.hom (pullback.fst W.obj.hom κ) J hi hJ ha hb
      hab g₀ hg₀
  -- The base change of `g` is determined by its composite with the first projection.
  have hfst (g : W ⟶ V) : ((FiniteEtaleScheme.pullback κ).map g).hom.left ≫
      pullback.fst V.obj.hom κ = pullback.fst W.obj.hom κ ≫ g.hom.left :=
    pullback.lift_fst _ _ _
  refine ⟨fun g g' hgg' ↦ ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_), fun h ↦ ?_⟩
  · -- Two morphisms with the same base change agree after the first projection, so they are
    -- both the unique lift of that composite.
    have h := hfst g
    rw [show (FiniteEtaleScheme.pullback κ).map g = (FiniteEtaleScheme.pullback κ).map g' from hgg',
      hfst g'] at h
    exact (hlift _ (by rw [Category.assoc, Over.w])).unique ⟨Over.w g.hom, h.symm⟩
      ⟨Over.w g'.hom, rfl⟩
  · -- Lift the composite of `h` with the first projection, and compare base changes on the
    -- two projections of the fibre product.
    let h' : pullback W.obj.hom κ ⟶ pullback V.obj.hom κ := h.hom.left
    have hsnd : h' ≫ pullback.snd V.obj.hom κ = pullback.snd W.obj.hom κ := Over.w h.hom
    obtain ⟨g, ⟨hg, hig⟩, -⟩ := hlift (h' ≫ pullback.fst V.obj.hom κ) <| by
      rw [Category.assoc, pullback.condition, reassoc_of% hsnd, pullback.condition]
    refine ⟨ObjectProperty.homMk (Over.homMk g hg), ObjectProperty.hom_ext _
      (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))⟩
    · exact (hfst _).trans hig
    · exact (pullback.lift_snd _ _ _).trans hsnd.symm

end TauCeti.IsLocalRing
