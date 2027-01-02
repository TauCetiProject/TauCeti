/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Transfer
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Algebra.Star.Subalgebra
import TauCeti.Topology.ContinuousMap.Compact
import TauCeti.Topology.ContinuousOn.Extension

/-!
# The continuous functional calculus of a closed star subalgebra

Let `B` be a Banach `⋆`-algebra over `𝕜 = ℝ` or `ℂ` carrying a continuous functional calculus
for the elements satisfying a predicate `q`, and let `S` be a closed star subalgebra of `B`.
Mathlib's `cfc_mem` says that `cfc f x` lies in `S` whenever `x` does. The first part of this
file draws the two consequences of that fact.

* **Spectral permanence.** For `x ∈ S` with `q x`, the spectrum of `x` in `S` equals its
  spectrum in `B` (`StarSubalgebra.spectrum_eq_of_predicate`): if `r - x` is invertible in `B`,
  its inverse is `cfc (fun t ↦ (r - t)⁻¹) x`, which lies in `S`. This needs no norm on `B`.
* **The calculus restricts.** `S` carries a continuous functional calculus for the elements
  satisfying `q` in `B` (`StarSubalgebra.continuousFunctionalCalculus`), computed by the
  calculus of `B` (`StarSubalgebra.coe_cfc`).

Transferring the second statement along a star algebra isomorphism onto the range gives the form
used in practice: a unital `⋆`-homomorphism `φ : A →⋆ₐ[𝕜] B` that is a closed embedding pulls the
continuous functional calculus of `B` back to `A`
(`StarAlgHom.continuousFunctionalCalculus_of_isClosedEmbedding`), and then commutes with it
(`StarAlgHom.map_cfc`). The motivating instance is a real `C⋆`-algebra embedded isometrically in
a complex one, such as the bounded operators on a real Hilbert space inside the bounded operators
on its complexification: the self-adjoint elements of the real algebra acquire a real continuous
functional calculus, which Mathlib constructs only for complex `C⋆`-algebras.

Mathlib's `StarSubalgebra.spectrum_eq` is the analogous spectral permanence statement for closed
complex star subalgebras of a complex `C⋆`-algebra, where it holds for every element. The
closed-subalgebra results use only the calculus of `B`, so they cover real subalgebras, but they
are restricted to the elements on which that calculus is defined.

The last part concerns a unital `⋆`-homomorphism `φ : A →⋆ₐ[𝕜] B` when both algebras already
carry a continuous functional calculus. If `φ` is injective and continuous, it preserves the
spectrum of every `a` such that `a` and `φ a` satisfy the two predicates, with no closed range
and no completeness (`StarAlgHom.spectrum_apply_eq_of_injective_of_continuous`). The closed-range
version `StarAlgHom.spectrum_apply_eq_of_injective_of_isClosed_range` instead needs no calculus
or topology on `A`, and between `C⋆`-algebras `StarAlgHom.spectrum_apply_eq_of_injective` in
`TauCeti.Analysis.CStarAlgebra.Spectrum.Permanence` holds for every element. If `φ` is moreover an
isometry into an algebra with an isometric calculus, the calculus of `A` is isometric
(`StarAlgHom.isometricContinuousFunctionalCalculus_of_isometry`).

## Main declarations

* `StarSubalgebra.spectrum_eq_of_predicate`: spectral permanence for the elements of a closed star
  subalgebra satisfying the predicate of the calculus.
* `StarSubalgebra.continuousFunctionalCalculus`: a closed star subalgebra inherits the continuous
  functional calculus.
* `StarSubalgebra.coe_cfc`: the inherited calculus is computed in the ambient algebra.
* `StarAlgHom.spectrum_apply_eq_of_injective_of_isClosed_range`: spectral permanence along an
  injective `⋆`-homomorphism with closed range.
* `StarAlgHom.continuousFunctionalCalculus_of_isClosedEmbedding`: a closed embedding of
  `⋆`-algebras pulls the continuous functional calculus back.
* `StarAlgHom.spectrum_apply_eq_of_injective_of_continuous`: spectral permanence along an
  injective continuous `⋆`-homomorphism between algebras with continuous functional calculi.
* `StarAlgHom.isometricContinuousFunctionalCalculus_of_isometry`: an isometric embedding into an
  algebra with an isometric calculus makes the calculus of the domain isometric.
-/

public section

open Topology

section Spectrum

variable {𝕜 B : Type*} {q : B → Prop} [RCLike 𝕜] [Ring B] [StarRing B] [Algebra 𝕜 B]
  [TopologicalSpace B] [IsTopologicalRing B] [StarModule 𝕜 B] [ContinuousStar B]
  [ContinuousFunctionalCalculus 𝕜 B q]

namespace StarSubalgebra

/-- **Spectral permanence** for a closed star subalgebra `S`: an element `x ∈ S` on which the
continuous functional calculus of the ambient algebra is defined has the same spectrum in `S` as
in the ambient algebra. -/
theorem spectrum_eq_of_predicate (S : StarSubalgebra 𝕜 B) [IsClosed (S : Set B)] {x : S}
    (hx : q x) : spectrum 𝕜 x = spectrum 𝕜 (x : B) := by
  refine (Set.Subset.antisymm (spectrum.subset_subalgebra x) fun r hr ↦ ?_).symm
  contrapose hr
  have hne : ∀ t ∈ spectrum 𝕜 (x : B), r - t ≠ 0 := fun t ht h ↦ hr (sub_eq_zero.1 h ▸ ht)
  rw [spectrum.notMem_iff] at hr ⊢
  let u := cfcUnits (fun t ↦ r - t) (x : B) hne
  have hu : (u : B) = algebraMap 𝕜 B r - x := by
    simp only [u, val_cfcUnits]
    rw [cfc_sub (fun _ ↦ r) (fun t ↦ t) (x : B), cfc_const r (x : B) hx, cfc_id' 𝕜 (x : B) hx]
  have hmem : ((u⁻¹ : Bˣ) : B) ∈ S := cfc_mem (𝕜' := 𝕜) _ x.property
  refine ⟨⟨algebraMap 𝕜 S r - x, ⟨_, hmem⟩, ?_, ?_⟩, rfl⟩ <;> ext
  · simp [hu]
  · simp [hu]

end StarSubalgebra

variable {A : Type*} [Ring A] [StarRing A] [Algebra 𝕜 A]

/-- **Spectral permanence** along an injective unital `⋆`-homomorphism `φ` with closed range: if
the continuous functional calculus of `B` is defined at `φ a`, then `φ a` has the same spectrum
as `a`. No topology on the domain of `φ` is involved. -/
theorem StarAlgHom.spectrum_apply_eq_of_injective_of_isClosed_range (φ : A →⋆ₐ[𝕜] B)
    (hφ : Function.Injective φ) (hφr : IsClosed (Set.range φ)) {a : A} (ha : q (φ a)) :
    spectrum 𝕜 (φ a) = spectrum 𝕜 a := by
  have : IsClosed (φ.range : Set B) := hφr
  let e := StarAlgEquiv.ofInjective φ hφ
  rw [← AlgEquiv.spectrum_eq e a]
  exact (φ.range.spectrum_eq_of_predicate (x := e a) ha).symm

end Spectrum

section Banach

variable {𝕜 A B : Type*} {p : A → Prop} {q : B → Prop} [RCLike 𝕜]
  [Ring A] [StarRing A] [Algebra 𝕜 A] [TopologicalSpace A]
  [NormedRing B] [StarRing B] [NormedAlgebra 𝕜 B] [CompleteSpace B] [StarModule 𝕜 B]
  [ContinuousStar B] [ContinuousFunctionalCalculus 𝕜 B q]

namespace StarSubalgebra

variable (S : StarSubalgebra 𝕜 B) [hS : IsClosed (S : Set B)]

/-- A closed star subalgebra `S` inherits the continuous functional calculus of the ambient
algebra, for the elements satisfying the same predicate there: the calculus of `x ∈ S` is the
ambient calculus of `x`, which takes values in `S` by `cfc_mem`. -/
theorem continuousFunctionalCalculus : ContinuousFunctionalCalculus 𝕜 S (fun x ↦ q x) where
  predicate_zero := by simpa using ContinuousFunctionalCalculus.predicate_zero (R := 𝕜) (A := B)
  compactSpace_spectrum x := by
    have : CompleteSpace S := hS.completeSpace_coe
    exact isCompact_iff_compactSpace.1 (spectrum.isCompact 𝕜 x)
  spectrum_nonempty x hx := by
    have : Nontrivial B := Function.Injective.nontrivial (f := ((↑) : S → B)) Subtype.val_injective
    rw [S.spectrum_eq_of_predicate hx]
    exact ContinuousFunctionalCalculus.spectrum_nonempty _ hx
  exists_cfc_of_predicate x hx := by
    have hsp := S.spectrum_eq_of_predicate hx
    let e : C(spectrum 𝕜 x, 𝕜) →⋆ₐ[𝕜] C(spectrum 𝕜 (x : B), 𝕜) :=
      ContinuousMap.compStarAlgHom' 𝕜 𝕜 ⟨Set.inclusion hsp.symm.subset, by fun_prop⟩
    have he : Function.Injective e := fun f g hfg ↦ by
      ext ⟨t, ht⟩
      simpa [e] using congr($hfg ⟨t, hsp ▸ ht⟩)
    have hmem (f) : cfcHom hx (e f) ∈ S := by
      simpa [cfcHom_eq_cfc_extend 0 hx] using cfc_mem (𝕜' := 𝕜) _ x.property
    let ψ := ((cfcHom hx).comp e).codRestrict S hmem
    have hψ (f) : (ψ f : B) = cfcHom hx (e f) := StarAlgHom.coe_codRestrict _ S hmem f
    refine ⟨ψ, ?_, ?_, ?_, fun f ↦ ?_, fun f ↦ ?_⟩
    · exact ((cfcHom_continuous hx).comp (ContinuousMap.continuous_precomp _)).subtype_mk _
    · exact (StarAlgHom.injective_codRestrict _ _ _).2 ((cfcHom_injective hx).comp he)
    · exact Subtype.ext ((hψ _).trans (cfcHom_id hx))
    · have hf : q (ψ f : B) := (hψ f).symm ▸ cfcHom_predicate hx _
      rw [S.spectrum_eq_of_predicate hf, hψ, cfcHom_map_spectrum]
      ext t
      exact ⟨fun ⟨s, hs⟩ ↦ ⟨_, hs⟩, fun ⟨s, hs⟩ ↦ ⟨⟨s, hsp ▸ s.property⟩, hs⟩⟩
    · exact (hψ f).symm ▸ cfcHom_predicate hx _

/-- The continuous functional calculus that a closed star subalgebra inherits is computed in the
ambient algebra. -/
@[simp]
theorem coe_cfc (f : 𝕜 → 𝕜) (x : S) :
    letI := S.continuousFunctionalCalculus
    ((cfc f x : S) : B) = cfc f (x : B) := by
  let := S.continuousFunctionalCalculus
  by_cases hx : q x
  · by_cases hf : ContinuousOn f (spectrum 𝕜 x)
    · exact S.subtype.map_cfc f x hf continuous_subtypeVal hx hx
    · rw [cfc_apply_of_not_continuousOn _ hf,
        cfc_apply_of_not_continuousOn _ (by rwa [← S.spectrum_eq_of_predicate hx]),
        ZeroMemClass.coe_zero]
  · rw [cfc_apply_of_not_predicate (p := fun x : S ↦ q x) _ hx,
      cfc_apply_of_not_predicate _ hx, ZeroMemClass.coe_zero]

end StarSubalgebra

/-- A unital `⋆`-homomorphism `φ : A →⋆ₐ[𝕜] B` which is a closed embedding pulls the continuous
functional calculus of `B` back to `A`, for elements `a` such that `φ a` satisfies the predicate
of the calculus of `B`. The calculus of `A` is then intertwined with that of `B` by
`StarAlgHom.map_cfc`. -/
theorem StarAlgHom.continuousFunctionalCalculus_of_isClosedEmbedding (φ : A →⋆ₐ[𝕜] B)
    (hφ : IsClosedEmbedding φ) (hpq : ∀ a, p a ↔ q (φ a)) : ContinuousFunctionalCalculus 𝕜 A p :=
  have : IsClosed (φ.range : Set B) := hφ.isClosed_range
  have := φ.range.continuousFunctionalCalculus
  let e := StarAlgEquiv.ofInjective φ hφ.injective
  have he (y : φ.range) : φ (e.symm y) = y := StarAlgHom.apply_ofInjective_symm _ y
  .transfer e.symm (hφ.isInducing.continuous_iff.2 <| by
      simpa [Function.comp_def, he] using continuous_subtypeVal)
    fun y ↦ by rw [hpq, he]

end Banach

section Isometry

variable {𝕜 A B : Type*} {p : A → Prop} {q : B → Prop} [RCLike 𝕜]
  [Ring A] [StarRing A] [Algebra 𝕜 A] [Ring B] [StarRing B] [Algebra 𝕜 B]

open ContinuousFunctionalCalculus in
/-- **Spectral permanence** along an injective continuous unital `⋆`-homomorphism `φ` between
algebras with continuous functional calculi: if `a` and `φ a` satisfy the predicates of the two
calculi, then `φ a` has the same spectrum as `a`. Neither closed range nor completeness is
needed; between `C⋆`-algebras, `StarAlgHom.spectrum_apply_eq_of_injective` needs no calculus and
holds for every element.

The statement and proof are adapted from Mathlib's `IsSelfAdjoint.map_spectrum_real`
(Jireh Loreaux, `Mathlib.Analysis.CStarAlgebra.Hom`), which is the case of self-adjoint elements
and the real spectrum. -/
theorem StarAlgHom.spectrum_apply_eq_of_injective_of_continuous [TopologicalSpace A]
    [ContinuousFunctionalCalculus 𝕜 A p] [TopologicalSpace B] [T2Space B]
    [ContinuousFunctionalCalculus 𝕜 B q] (φ : A →⋆ₐ[𝕜] B) (hφ : Function.Injective φ)
    (hφc : Continuous φ) {a : A} (ha : p a) (hb : q (φ a)) :
    spectrum 𝕜 (φ a) = spectrum 𝕜 a := by
  refine (AlgHom.spectrum_apply_subset φ a).antisymm fun x hx ↦ ?_
  -- A point `x` of the spectrum of `a` outside that of `φ a` is detected by a continuous function
  -- vanishing on the spectrum of `φ a`: its calculus at `a` is nonzero, its image under `φ` zero.
  by_contra hx'
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isCompact_spectrum (R := 𝕜) (φ a)).isClosed (isClosed_singleton (x := x)) (by simpa)
  let g : 𝕜 → 𝕜 := fun t ↦ (f t : 𝕜)
  have hg : Continuous g := RCLike.continuous_ofReal.comp f.continuous
  have h0 : φ (cfc g a) = 0 := calc
    φ (cfc g a) = cfc g (φ a) := φ.map_cfc g a hg.continuousOn hφc ha hb
    _ = cfc (0 : 𝕜 → 𝕜) (φ a) := cfc_congr fun t ht ↦ by simp [g, hf0 ht]
    _ = 0 := cfc_zero 𝕜 (φ a)
  rw [map_eq_zero_iff φ hφ, ← cfc_zero 𝕜 a] at h0
  have h := eqOn_of_cfc_eq_cfc h0 hg.continuousOn continuous_zero.continuousOn ha hx
  simp [g, hf1 (Set.mem_singleton x)] at h

open scoped ContinuousFunctionalCalculus in
/-- An isometric unital `⋆`-homomorphism `φ` into an algebra with an isometric continuous
functional calculus makes the calculus of its domain isometric, provided `φ` carries the
predicate of the calculus of the domain to that of the codomain. For the self-adjoint predicate
on both sides, this hypothesis is `IsSelfAdjoint.map`. -/
theorem StarAlgHom.isometricContinuousFunctionalCalculus_of_isometry [MetricSpace A]
    [ContinuousFunctionalCalculus 𝕜 A p] [MetricSpace B]
    [IsometricContinuousFunctionalCalculus 𝕜 B q] (φ : A →⋆ₐ[𝕜] B) (hφ : Isometry φ)
    (hpq : ∀ a, p a → q (φ a)) : IsometricContinuousFunctionalCalculus 𝕜 A p := by
  refine { isometric := ?_ }
  intro a ha
  have hb := hpq a ha
  -- Spectral permanence identifies the two sup metrics.
  have hσ := φ.spectrum_apply_eq_of_injective_of_continuous hφ.injective hφ.continuous ha hb
  let e := Homeomorph.setCongr hσ
  have he (f : C(spectrum 𝕜 a, 𝕜)) : φ (cfcHom ha f) = cfcHom hb (f.comp e.toContinuousMap) := by
    set g : 𝕜 → 𝕜 := Function.extend Subtype.val f 0
    have hgf (x : spectrum 𝕜 a) : g x = f x := Subtype.val_injective.extend_apply f 0 x
    have hg : ContinuousOn g (spectrum 𝕜 a) := f.continuous.continuousOn_extend_subtypeVal 0
    rw [cfcHom_eq_cfc_extend 0 ha, φ.map_cfc g a hg hφ.continuous ha hb,
      cfc_apply g (φ a) hb (hg.mono hσ.subset)]
    exact congrArg (cfcHom hb) (ContinuousMap.ext fun x ↦ hgf (e x))
  intro f g
  rw [← hφ.edist_eq, he, he, (isometry_cfcHom (φ a) hb).edist_eq,
    ← e.compLinearIsometryEquiv_apply 𝕜 𝕜 f, ← e.compLinearIsometryEquiv_apply 𝕜 𝕜 g]
  exact (e.compLinearIsometryEquiv 𝕜 𝕜).edist_map f g

end Isometry
