/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Gluing
import Mathlib.RingTheory.Smooth.NoetherianDescent
import TauCeti.AlgebraicGeometry.Frobenius.Etale
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.RingTheory.Perfect.IsPRadical.FrobeniusLift

/-!
# Topological invariance of the small étale site in characteristic `p`

Let `f : X ⟶ Y` be a universal homeomorphism of schemes with `p = 0` on `Y`. Then base change along
`f` is an equivalence `Y.Etale ⥤ X.Etale`
(`AlgebraicGeometry.Scheme.Hom.isEquivalence_smallEtaleBaseChange_of_natCast_eq_zero`). There are no
finiteness, reducedness or separation hypotheses. This is Stacks, Tag 04DZ, for schemes over `𝔽_p`.

Full faithfulness holds for every universal homeomorphism
(`AlgebraicGeometry.Scheme.Hom.full_smallEtaleBaseChange`), and essential surjectivity reduces to
affine schemes (`AlgebraicGeometry.Scheme.Hom.essSurj_smallEtaleBaseChange_of_isAffineOpen`).
There `f` is given by a `p`-radical ring map `A → B`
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
  obtain ⟨top, h₁⟩ := exists_isPullback_of_algEquiv_tensorProduct v rfl e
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

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsUniversalHomeomorphism f]

/-- **Étale schemes descend along universal homeomorphisms in characteristic `p`.** If
`f : X ⟶ Y` is a universal homeomorphism and `p = 0` on `Y`, then every étale `X`-scheme is the base
change along `f` of an étale `Y`-scheme. -/
theorem essSurj_smallEtaleBaseChange_of_natCast_eq_zero (p : ℕ) [Fact p.Prime]
    (hY : (p : Γ(Y, ⊤)) = 0) : f.smallEtaleBaseChange.EssSurj := by
  refine f.essSurj_smallEtaleBaseChange_of_isAffineOpen fun U hU V _ v _ ↦ ?_
  have : IsAffine U := hU
  have : IsAffine (f ⁻¹ᵁ U) := hU.preimage f
  have : IsUniversalHomeomorphism (f ∣_ U) := IsZariskiLocalAtTarget.restrict ‹_› U
  have : IsUniversalHomeomorphism (Spec.map (f ∣_ U).appTop) := by
    rw [← MorphismProperty.cancel_left_of_respectsIso @IsUniversalHomeomorphism
      (f ⁻¹ᵁ U).toScheme.isoSpec.hom, Scheme.isoSpec_hom_naturality]
    infer_instance
  have hU₀ := natCast_eq_zero_of_hom U.ι hY
  have := IsUniversalHomeomorphism.isPRadical p (f ∣_ U).appTop hU₀
  exact TauCeti.AlgebraicGeometry.exists_etale_isPullback_specMap p (f ∣_ U).appTop.hom hU₀ v

/-- **Topological invariance of the small étale site in characteristic `p`** (Stacks, Tag 04DZ). If
`f : X ⟶ Y` is a universal homeomorphism and `p = 0` on `Y`, then base change along `f` is an
equivalence from étale `Y`-schemes to étale `X`-schemes. -/
theorem isEquivalence_smallEtaleBaseChange_of_natCast_eq_zero (p : ℕ) [Fact p.Prime]
    (hY : (p : Γ(Y, ⊤)) = 0) : f.smallEtaleBaseChange.IsEquivalence where
  essSurj := f.essSurj_smallEtaleBaseChange_of_natCast_eq_zero p hY

end AlgebraicGeometry.Scheme.Hom
