/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsPerfectClosure
public import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Gluing
import Mathlib.RingTheory.Smooth.NoetherianDescent
import TauCeti.AlgebraicGeometry.Frobenius.Etale
import TauCeti.RingTheory.Perfect.FrobeniusLift
import TauCeti.RingTheory.Perfect.UniversalHomeomorphism

/-!
# Topological invariance of the small étale site in characteristic `p`

Let `f : X ⟶ Y` be a universal homeomorphism of schemes with `p = 0` on `Y`. Then base change along
`f` is an equivalence `Y.Etale ⥤ X.Etale`
(`AlgebraicGeometry.Scheme.Hom.isEquivalence_smallEtaleBaseChange_of_natCast_eq_zero`). There are no
finiteness, reducedness or separation hypotheses. This is Stacks, Tag 04DZ, for schemes over `𝔽_p`.

Full faithfulness holds for every universal homeomorphism
(`AlgebraicGeometry.Scheme.Hom.full_smallEtaleBaseChange`), and essential surjectivity is local on
the étale `X`-scheme
(`AlgebraicGeometry.Scheme.Hom.mem_essImage_smallEtaleBaseChange_of_isBasis`), which reduces to
affine schemes. There `f` is given by a `p`-radical ring map `A → B`
(`TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.isPRadical`). An étale `B`-algebra comes from
an étale algebra over a finitely generated subring `B₀` of `B`, and some power of the Frobenius of
`B₀` followed by `B₀ → B` factors as `B₀ → A → B` (`IsPRadical.exists_ringHom_comp_eq_pow`). As
étale schemes are their own Frobenius twists
(`AlgebraicGeometry.Scheme.Hom.isPullback_iterateFrobenius_of_etale`), base change along `B₀ → A`
produces the required étale `A`-scheme.

## References

* The Stacks Project, [Tag 04DZ](https://stacks.math.columbia.edu/tag/04DZ), topological
  invariance of the small étale site.
* The Stacks Project, [Tag 0CNF](https://stacks.math.columbia.edu/tag/0CNF), universal
  homeomorphisms in characteristic `p`.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable (p : ℕ) [Fact p.Prime]

/-- **Universal homeomorphisms in characteristic `p` are `p`-radical** (Stacks, Tag 0CNF). If
`p = 0` in `R` and `Spec S ⟶ Spec R` is a universal homeomorphism, then every element of `S` has
some `p ^ n`-th power in the image of `R`, and the kernel of `R ⟶ S` is nil. -/
theorem IsUniversalHomeomorphism.isPRadical {R S : CommRingCat.{u}} (φ : R ⟶ S)
    [IsUniversalHomeomorphism (Spec.map φ)] (hR : (p : R) = 0) : IsPRadical φ.hom p := by
  obtain ⟨hint, hφ, -⟩ := (IsUniversalHomeomorphism.SpecMap_iff φ).mp ‹_›
  exact .of_bijective_comap_of_injective_comp φ.hom p hR hint
    (IsUniversalHomeomorphism.isHomeomorph (Spec.map φ)).bijective hφ

/-- If `V` is affine over `Spec B` and `Γ(V, ⊤) ≅ B ⊗[B₀] C₀` as `B`-algebras, then `V` is the base
change of `Spec C₀` along `Spec B ⟶ Spec B₀`. -/
private theorem exists_isPullback_specMap_algebraMap {B₀ B C₀ : Type u} [CommRing B₀] [CommRing B]
    [CommRing C₀] [Algebra B₀ B] [Algebra B₀ C₀] {V : Scheme.{u}} [IsAffine V]
    (v : V ⟶ Spec (.of B)) [Algebra B Γ(V, ⊤)]
    (halg : algebraMap B Γ(V, ⊤) = ((Scheme.ΓSpecIso (.of B)).inv ≫ v.appTop).hom)
    (e : Γ(V, ⊤) ≃ₐ[B] B ⊗[B₀] C₀) :
    ∃ top : V ⟶ Spec (.of C₀), IsPullback top v
      (Spec.map (CommRingCat.ofHom (algebraMap B₀ C₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap B₀ B))) := by
  have hv : V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap B Γ(V, ⊤))) = v := by
    rw [halg]
    change V.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (.of B)).inv ≫ v.appTop) = v
    rw [Spec.map_comp, Scheme.isoSpec_hom_naturality_assoc, Scheme.isoSpec_Spec_hom,
      ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  let i : V ≅ Spec (.of (B ⊗[B₀] C₀)) :=
    V.isoSpec ≪≫ Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op
  have hi : i.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[B₀] C₀))) = v := by
    refine Eq.trans ?_ hv
    change (V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom)) ≫ _ = _
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3
    exact RingHom.ext e.symm.commutes
  have h := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct B₀ B C₀).flip
  have hi' : IsPullback i.hom v
      (Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[B₀] C₀)))) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [hi, Category.comp_id]⟩
  exact ⟨_, by simpa only [Category.id_comp] using hi'.paste_horiz h⟩

/-- For a `p`-radical ring map `φ : A →+* B` with `p = 0` in `A`, every affine étale `B`-scheme is
the base change of an étale `A`-scheme. It is the base change of an étale scheme `C₀` over a
finitely generated subring `B₀` of `B`, on which some power of Frobenius factors through `A`; since
the Frobenius square of `C₀` is cartesian, the base change of `C₀` along `B₀ →+* A` will do. -/
private theorem exists_etale_isPullback_specMap {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) [IsPRadical φ p] (hA : (p : A) = 0) {V : Scheme.{u}} [IsAffine V]
    (v : V ⟶ Spec (.of B)) [Etale v] :
    ∃ (U : Scheme.{u}) (u : U ⟶ Spec (.of A)) (g : V ⟶ U),
      Etale u ∧ IsPullback g v u (Spec.map (CommRingCat.ofHom φ)) := by
  let _ : Algebra B Γ(V, ⊤) := ((Scheme.ΓSpecIso (.of B)).inv ≫ v.appTop).hom.toAlgebra
  have : Algebra.Etale B Γ(V, ⊤) := (v.etale_iff_algebraEtale rfl).mp ‹_›
  -- `V` comes from an étale algebra `C₀` over a finitely generated subring `B₀` of `B`
  obtain ⟨B₀, C₀, _, _, hB₀, hC₀, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg ℤ B Γ(V, ⊤)
  obtain ⟨n, γ, hγ⟩ := IsPRadical.exists_ringHom_comp_eq_pow φ p hA B₀ hB₀
  let ι : Spec (.of B) ⟶ Spec (.of B₀) := Spec.map (CommRingCat.ofHom (algebraMap B₀ B))
  let c : Spec (.of C₀) ⟶ Spec (.of B₀) := Spec.map (CommRingCat.ofHom (algebraMap B₀ C₀))
  have hc : Etale c := etale_specAlgebraMap (R := B₀) (A := C₀)
  obtain ⟨top, h₁⟩ := exists_isPullback_specMap_algebraMap v rfl e
  have hB : (p : B) = 0 := by simpa using congrArg φ hA
  have hB₀p : (p : Γ(Spec (.of B₀), ⊤)) = 0 := by
    have : (p : B₀) = 0 := Subtype.val_injective (by simpa using hB)
    simpa using congr((Scheme.ΓSpecIso (.of B₀)).inv $this)
  -- the inclusion of `B₀` followed by a power of Frobenius factors through `A`
  have hγ' : ι ≫ (Spec (.of B₀)).iterateFrobenius p hB₀p n =
      Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom γ) := by
    rcases subsingleton_or_nontrivial B with hB' | hB'
    · have : IsEmpty (Spec (.of B)) := inferInstanceAs (IsEmpty (PrimeSpectrum B))
      exact isInitialOfIsEmpty.hom_ext _ _
    have : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hB
    rw [← Scheme.iterateFrobenius_naturality (Scheme.natCast_spec_eq_zero (.of B)) hB₀p,
      ← Scheme.Spec_map_iterateFrobenius, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext s
    simp [iterateFrobenius_def, hγ]
  -- the Frobenius square of the étale morphism `c` is cartesian
  have h₂ := h₁.paste_horiz (Scheme.Hom.isPullback_iterateFrobenius_of_etale c p hB₀p n)
  rw [hγ'] at h₂
  have h₃ := IsPullback.of_hasPullback c (Spec.map (CommRingCat.ofHom γ))
  exact ⟨_, _, h₃.lift _ (v ≫ Spec.map (CommRingCat.ofHom φ))
      (h₂.w.trans (Category.assoc _ _ _).symm),
    inferInstanceAs (Etale (pullback.snd c _)),
    .of_right (by rw [h₃.lift_fst]; exact h₂) (h₃.lift_snd _ _ _) h₃⟩

/-- For a universal homeomorphism `f : X ⟶ Y` of affine schemes with `p = 0` on `Y`, every affine
étale `X`-scheme is the base change of an étale `Y`-scheme. -/
private theorem exists_etale_isPullback_of_isAffine {X Y V : Scheme.{u}} [IsAffine X] [IsAffine Y]
    [IsAffine V] (f : X ⟶ Y) [IsUniversalHomeomorphism f] (hY : (p : Γ(Y, ⊤)) = 0) (v : V ⟶ X)
    [Etale v] :
    ∃ (U : Scheme.{u}) (u : U ⟶ Y) (g : V ⟶ U), Etale u ∧ IsPullback g v u f := by
  have hf : X.isoSpec.hom ≫ Spec.map f.appTop = f ≫ Y.isoSpec.hom :=
    Scheme.isoSpec_hom_naturality f
  have : IsUniversalHomeomorphism (Spec.map f.appTop) := by
    rw [← MorphismProperty.cancel_left_of_respectsIso @IsUniversalHomeomorphism X.isoSpec.hom, hf]
    infer_instance
  have := IsUniversalHomeomorphism.isPRadical p f.appTop hY
  obtain ⟨U, u, g, hu, h⟩ := exists_etale_isPullback_specMap p f.appTop.hom hY
    (v ≫ X.isoSpec.hom)
  refine ⟨U, u ≫ Y.isoSpec.inv, g, inferInstance, ?_⟩
  have h' : IsPullback (Spec.map f.appTop) X.isoSpec.inv Y.isoSpec.inv f :=
    .of_vert_isIso ⟨by rw [Iso.comp_inv_eq, Category.assoc, ← hf, Iso.inv_hom_id_assoc]⟩
  simpa using h.paste_vert h'

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsUniversalHomeomorphism f]

/-- **Étale schemes descend along universal homeomorphisms in characteristic `p`.** If
`f : X ⟶ Y` is a universal homeomorphism and `p = 0` on `Y`, then every étale `X`-scheme is the base
change along `f` of an étale `Y`-scheme. -/
theorem essSurj_smallEtaleBaseChange_of_natCast_eq_zero (p : ℕ) [Fact p.Prime]
    (hY : (p : Γ(Y, ⊤)) = 0) : f.smallEtaleBaseChange.EssSurj where
  mem_essImage V := by
    refine f.mem_essImage_smallEtaleBaseChange_of_isBasis V
      (TopologicalSpace.Opens.isBasis_iff_nbhd.mpr ?_)
    intro O x hx
    let q : V.left ⟶ Y := V.hom ≫ f
    obtain ⟨Y', (hY' : IsAffineOpen (X := Y) Y'), hxY', -⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
        (TopologicalSpace.Opens.mem_top (q x))
    let Y' : Y.Opens := Y'
    obtain ⟨W, (hW : IsAffineOpen (X := V.left) W), hxW, hle⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp V.left.isBasis_affineOpens
      (show x ∈ O ⊓ q ⁻¹ᵁ Y' from ⟨hx, hxY'⟩)
    let W : V.left.Opens := W
    refine ⟨W, (f.mem_essImage_smallEtaleBaseChange_iff _).mpr ?_, hxW, hle.trans inf_le_left⟩
    have : IsAffine Y' := hY'
    have : IsAffine (f ⁻¹ᵁ Y') := hY'.preimage f
    have : IsAffine W := hW
    have : AlgebraicGeometry.Etale (V.hom : V.left ⟶ X) := V.prop
    let v : W.toScheme ⟶ f ⁻¹ᵁ Y' := IsOpenImmersion.lift (f ⁻¹ᵁ Y').ι (W.ι ≫ V.hom) (by
      rintro _ ⟨w, rfl⟩
      have h : (W.ι ≫ V.hom) w ∈ f ⁻¹ᵁ Y' := (hle w.property).2
      exact (Scheme.Opens.range_ι (f ⁻¹ᵁ Y')).ge h)
    have hv : v ≫ (f ⁻¹ᵁ Y').ι = W.ι ≫ V.hom := IsOpenImmersion.lift_fac _ _ _
    have : AlgebraicGeometry.Etale v :=
      have : AlgebraicGeometry.Etale (v ≫ (f ⁻¹ᵁ Y').ι) := hv ▸ inferInstance
      .of_comp v (f ⁻¹ᵁ Y').ι
    have : IsUniversalHomeomorphism (f ∣_ Y') := IsZariskiLocalAtTarget.restrict ‹_› Y'
    obtain ⟨U, u, g, hu, h⟩ := TauCeti.AlgebraicGeometry.exists_etale_isPullback_of_isAffine p
      (f ∣_ Y') (natCast_eq_zero_of_hom Y'.ι hY) v
    have h' := h.paste_vert (isPullback_morphismRestrict f Y')
    rw [hv] at h'
    exact ⟨U, u ≫ Y'.ι, g, inferInstance, h'⟩

/-- **Topological invariance of the small étale site in characteristic `p`** (Stacks, Tag 04DZ). If
`f : X ⟶ Y` is a universal homeomorphism and `p = 0` on `Y`, then base change along `f` is an
equivalence from étale `Y`-schemes to étale `X`-schemes. -/
theorem isEquivalence_smallEtaleBaseChange_of_natCast_eq_zero (p : ℕ) [Fact p.Prime]
    (hY : (p : Γ(Y, ⊤)) = 0) : f.smallEtaleBaseChange.IsEquivalence where
  essSurj := f.essSurj_smallEtaleBaseChange_of_natCast_eq_zero p hY

end AlgebraicGeometry.Scheme.Hom
