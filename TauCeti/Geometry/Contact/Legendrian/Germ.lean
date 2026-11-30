/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Legendrian.Neighborhood
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift
import TauCeti.Geometry.Contact.OneJet.Connection
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Contactomorphisms of Legendrian neighbourhood germs

Let `α` and `α'` be contact forms on manifolds `M` and `M'` of dimension `2 n + 1`, and let
`ι : Λ → M` and `ι' : Λ' → M'` be smooth embeddings of `n`-manifolds which are Legendrian for
`ker α` and `ker α'`. The contact forms trivialize the contact lines `TM ⧸ ker α` and
`TM' ⧸ ker α'`, so an isomorphism of contact lines along `Λ`, over a diffeomorphism
`ψ : Λ → Λ'`, is multiplication by a smooth nowhere vanishing function `c` on `Λ`. This file proves
that every such pair `(ψ, c)` is realized by a contactomorphism of neighbourhood germs: there is a
partial diffeomorphism `Φ` from a neighbourhood of `ι(Λ)` to `M'` with `Φ ∘ ι = ι' ∘ ψ` and
`Φ^* α' = h α` on its source, for a function `h` with `h (ι q) = c q`
(`exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_of_isLegendrianImmersion`, in the namespace
`TauCeti.SmoothEmbedding`). So `Φ` carries `ker α` onto `ker α'` and induces exactly the given
isomorphism of contact lines along `Λ`: `α'(dΦ v) = c q α(v)` at `ι q`. For `c = 1` the map is a
strict contactomorphism, `Φ^* α' = α`
(`exists_partialDiffeomorph_comp_eq_mpullback_eq_of_isLegendrianImmersion`). In particular any
two Legendrian embeddings of the same manifold have strictly contactomorphic neighbourhood germs.
Neither compactness of `Λ` nor closedness of the images is assumed, and `c` may be negative, in
which case `Φ` reverses the coorientations.

This is the Legendrian case of the isotropic neighbourhood theorem, where the conformal symplectic
normal bundle vanishes and the data are `ψ` and the identification of contact lines alone. The
proof passes through the one-jet spaces `J¹Λ = T^* Λ × ℝ` and `J¹Λ'`, with the contact forms
`dz - λ` and `dz - λ'`.

* **The local models.** The strict Legendrian neighbourhood theorem
  (`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_mpullback_eq_contactization`) gives partial
  diffeomorphisms `φ` from `J¹Λ` to `M` and `φ'` from `J¹Λ'` to `M'`, defined near the zero
  sections, with `φ(0_q, 0) = ι q`, `φ^* α = dz - λ`, and likewise for `φ'`.
* **Rescaling the contact line.** The frame change `(q, p, z) ↦ (q, c q p, c q z)` followed by the
  connection shift by `-c⁻¹ dc` pulls `dz - λ` back to `c (dz - λ)` and fixes the zero section
  (`mpullback_connectionFrameChange_trans_connectionShift_contactization_liouvilleForm`, in the
  namespace `TauCeti.CotangentBundle`).
* **Changing the base.** The one-jet lift `(p, z) ↦ (T^* ψ p, z)` of `ψ` pulls `dz - λ'` back to
  `dz - λ` (`Diffeomorph.mpullback_prodCongr_cotangent_contactization_liouvilleForm`), since the
  cotangent lift preserves the Liouville forms, and it carries the zero section over `q` to the
  zero section over `ψ q`.

Composing, `Φ = φ' ∘ D ∘ φ⁻¹` with `D` the rescaling followed by the one-jet lift, and
`Φ^* α' = (c ∘ π ∘ φ⁻¹) α` for the projection `π : J¹Λ → Λ`.

## Main results

* `Diffeomorph.mpullback_prodCongr_cotangent_contactization_liouvilleForm`: the one-jet lift of a
  diffeomorphism is a strict contactomorphism of one-jet spaces.
All declarations below except the first are in the namespace `TauCeti.SmoothEmbedding`.

* `exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_of_isLegendrianImmersion`:
  a diffeomorphism of Legendrian submanifolds and an isomorphism of their contact lines extend
  to a contactomorphism of neighbourhood germs inducing them.
* `exists_partialDiffeomorph_comp_eq_mpullback_eq_of_isLegendrianImmersion`:
  a diffeomorphism of Legendrian submanifolds extends to a strict contactomorphism of
  neighbourhood germs.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (neighbourhoods of isotropic and Legendrian submanifolds).
* A. Kriegl, P. W. Michor, *The Convenient Setting of Global Analysis*, Mathematical Surveys and
  Monographs 53, AMS (1997), Proposition 43.18.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace Diffeomorph

open TauCeti TauCeti.CotangentBundle

variable {E H Λ E' H' Λ' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Λ] [ChartedSpace H Λ] [IsManifold I ∞ Λ]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace Λ'] [ChartedSpace H' Λ'] [IsManifold I' ∞ Λ']

/-- **One-jet lifts are strict contactomorphisms.** For a diffeomorphism `ψ : Λ → Λ'`, the one-jet
lift `(p, z) ↦ (T^* ψ p, z)` of `ψ`, the cotangent lift of `ψ` times the identity of `ℝ`, pulls the
contact form `dz - λ'` of `J¹Λ' = T^* Λ' × ℝ` back to the contact form `dz - λ` of `J¹Λ`. -/
theorem mpullback_prodCongr_cotangent_contactization_liouvilleForm (ψ : Λ ≃ₘ⟮I, I'⟯ Λ') :
    SmoothForm.mpullback (ψ.cotangent.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞))
        (ψ.cotangent.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).contMDiff
        (liouvilleForm I' Λ').contactization =
      (liouvilleForm I Λ).contactization := by
  rw [SmoothForm.mpullback_congr _ (ψ.cotangent.contMDiff.prodMap contMDiff_id)
      (by rw [coe_prodCongr, coe_refl]),
    SmoothForm.mpullback_prodMap_contactization ψ.cotangent.contMDiff,
    mpullback_cotangent_liouvilleForm]

/-- A diffeomorphism `ψ : Λ → Λ'` and a smooth nowhere vanishing function `c` on `Λ` are realized
by a diffeomorphism `D` of one-jet spaces which carries the zero section over `q` to the zero
section over `ψ q` and pulls `dz - λ'` back to `c (dz - λ)`: the rescaling of the contact line by
`c` followed by the one-jet lift of `ψ`. -/
private theorem exists_diffeomorph_mpullback_contactization_eq_smul (ψ : Λ ≃ₘ⟮I, I'⟯ Λ')
    {c : Λ → ℝ} (hc : ContMDiff I 𝓘(ℝ) ∞ c) (hc₀ : ∀ q, c q ≠ 0) :
    ∃ D : (CotangentBundle I Λ × ℝ) ≃ₘ⟮(I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ),
        (I'.prod 𝓘(ℝ, E' →L[ℝ] ℝ)).prod 𝓘(ℝ)⟯ (CotangentBundle I' Λ' × ℝ),
      (∀ q, D (zeroSection (E →L[ℝ] ℝ) (fun x : Λ ↦ TangentSpace I x →L[ℝ] ℝ) q, 0) =
        (zeroSection (E' →L[ℝ] ℝ) (fun x : Λ' ↦ TangentSpace I' x →L[ℝ] ℝ) (ψ q), 0)) ∧
      ∀ w, TauCeti.mpullback _ _ D (liouvilleForm I' Λ').contactization.val w =
        c w.1.proj • (liouvilleForm I Λ).contactization.val w := by
  -- The one-form `-c⁻¹ dc` on `Λ`.
  obtain ⟨a, ha⟩ : ∃ a : SmoothForm I Λ ℝ 1,
      a.val = -fun q ↦ (c q)⁻¹ • mextDeriv (RoughForm.ofFunction I c) q :=
    ⟨-SmoothForm.funSMulₗ (show C^∞⟮I, Λ; ℝ⟯ from ⟨fun q ↦ (c q)⁻¹, hc.inv₀ hc₀⟩)
      (mextDerivₗ I 0 (SmoothForm.ofFunction (show C^∞⟮I, Λ; ℝ⟯ from ⟨c, hc⟩))), by
        rw [SmoothForm.neg_toRoughForm, SmoothForm.coe_funSMulₗ, mextDerivₗ_apply,
          SmoothForm.coe_ofFunction]
        -- Both sides are `-c⁻¹ dc`, with `c` and `c⁻¹` read through the bundled smooth maps.
        rfl⟩
  refine ⟨((connectionFrameChange I hc hc₀).trans (connectionShift I a)).trans
    (ψ.cotangent.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)), fun q ↦ ?_, fun w ↦ ?_⟩
  · rw [coe_trans, coe_trans, Function.comp_apply, Function.comp_apply,
      connectionFrameChange_zeroSection, connectionShift_zeroSection, coe_prodCongr, coe_refl,
      Prod.map_apply, ψ.cotangent_zeroSection, id_eq]
  · rw [← SmoothForm.coe_mpullback _ (Diffeomorph.contMDiff _), SmoothForm.mpullback_trans,
      mpullback_prodCongr_cotangent_contactization_liouvilleForm,
      mpullback_connectionFrameChange_trans_connectionShift_contactization_liouvilleForm hc hc₀ ha]

end Diffeomorph

namespace TauCeti.SmoothEmbedding

section Conjugation

variable {F G M F' G' M' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
  [TopologicalSpace M'] [ChartedSpace G' M'] [IsManifold J' ∞ M']
  {α : SmoothForm J M ℝ 1} {α' : SmoothForm J' M' ℝ 1}

/-- Conjugating a diffeomorphism `D : X → X'` which pulls a one-form `θ'` back to `f θ` by partial
diffeomorphisms `φ : X → M` and `φ' : X' → M'` with `φ^* α = θ` and `φ'^* α' = θ'` on their sources
gives the partial diffeomorphism `φ' ∘ D ∘ φ⁻¹`, which pulls `α'` back to `(f ∘ φ⁻¹) α` on its
source. -/
private theorem mpullback_symm_trans_trans_apply {EX HX X EX' HX' X' : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX] {K : ModelWithCorners ℝ EX HX}
    [TopologicalSpace X] [ChartedSpace HX X] [NormedAddCommGroup EX'] [NormedSpace ℝ EX']
    [TopologicalSpace HX'] {K' : ModelWithCorners ℝ EX' HX'} [TopologicalSpace X']
    [ChartedSpace HX' X'] (φ : PartialDiffeomorph K J X M ∞) (φ' : PartialDiffeomorph K' J' X' M' ∞)
    (D : X ≃ₘ⟮K, K'⟯ X') {θ : RoughForm K X ℝ 1} {θ' : RoughForm K' X' ℝ 1} {f : X → ℝ}
    (hφ : ∀ y ∈ φ.source, TauCeti.mpullback K J φ α.val y = θ y)
    (hφ' : ∀ y ∈ φ'.source, TauCeti.mpullback K' J' φ' α'.val y = θ' y)
    (hD : ∀ y, TauCeti.mpullback K K' D θ' y = f y • θ y) {x : M}
    (hx : x ∈ (φ.symm.trans (D.toPartialDiffeomorph.trans φ')).source) :
    TauCeti.mpullback J J' (φ.symm.trans (D.toPartialDiffeomorph.trans φ')) α'.val x =
      f (φ.symm x) • α.val x := by
  rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.trans_source] at hx
  obtain ⟨hxt, -, hDy⟩ := hx
  rw [mem_preimage, Diffeomorph.coe_toPartialDiffeomorph] at hDy
  have hy : φ.symm x ∈ φ.source := φ.map_target hxt
  -- The map `φ' ∘ D` pulls `α'` back to `f θ = f φ^* α` at `φ⁻¹ x`.
  have hG : TauCeti.mpullback K J' (φ' ∘ D) α'.val (φ.symm x) =
      f (φ.symm x) • TauCeti.mpullback K J φ α.val (φ.symm x) := by
    rw [mpullback_comp_at (D.mdifferentiable (by simp) _) (φ'.mdifferentiableAt (by simp) hDy),
      hφ _ hy, ← hD]
    ext w
    rw [mpullback_apply, hφ' _ hDy, mpullback_apply]
  -- Near `x`, `φ ∘ φ⁻¹` is the identity, so `φ⁻¹` pulls `φ^* α` back to `α` at `x`.
  have hα : TauCeti.mpullback J K φ.symm (TauCeti.mpullback K J φ α.val) x = α.val x := by
    rw [← mpullback_comp_at (φ.symm.mdifferentiableAt (by simp) hxt)
        (φ.mdifferentiableAt (by simp) hy),
      Filter.EventuallyEq.mpullback_eq (f := ⇑φ ∘ ⇑φ.symm) (g := _root_.id)
        (Filter.eventually_of_mem (φ.open_target.mem_nhds hxt) fun _ hz ↦ by
          rw [Function.comp_apply, id_eq]
          exact φ.right_inv hz),
      mpullback_id]
  rw [PartialDiffeomorph.coe_trans, PartialDiffeomorph.coe_trans,
    Diffeomorph.coe_toPartialDiffeomorph, mpullback_comp_at (φ.symm.mdifferentiableAt (by simp) hxt)
      ((φ'.mdifferentiableAt (by simp) hDy).comp _ (D.mdifferentiable (by simp) _))]
  ext v
  rw [mpullback_apply, hG, ContinuousAlternatingMap.smul_apply, ← hα,
    ContinuousAlternatingMap.smul_apply]
  simp only [mpullback_apply]

end Conjugation

variable {E H Λ F G M E' H' Λ' F' G' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace Λ] [ChartedSpace H Λ] [IsManifold I ∞ Λ]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [T2Space M]
  [SecondCountableTopology M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  [TopologicalSpace Λ'] [ChartedSpace H' Λ'] [IsManifold I' ∞ Λ']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'} [J'.Boundaryless]
  [TopologicalSpace M'] [ChartedSpace G' M'] [IsManifold J' ∞ M'] [T2Space M']
  [SecondCountableTopology M']
  {α : SmoothForm J M ℝ 1} {α' : SmoothForm J' M' ℝ 1}

/-- **Contactomorphisms of Legendrian neighbourhood germs.** Let `α` and `α'` be contact forms on
Hausdorff second-countable manifolds `M` and `M'`, and let `ι : Λ → M` and `ι' : Λ' → M'` be smooth
embeddings, `Λ` nonempty, which are Legendrian for `ker α` and `ker α'`. Let `ψ : Λ → Λ'` be a
diffeomorphism and `c` a smooth nowhere vanishing function on `Λ`, the isomorphism of contact lines
along `Λ` read in the trivializations given by `α` and `α'`. Then there is a partial diffeomorphism
`Φ` from `M` to `M'` whose source contains `ι(Λ)`, with `Φ ∘ ι = ι' ∘ ψ` and `Φ^* α' = h α` on its
source, for a function `h` taking only values of `c`, with `h (ι q) = c q`. So `Φ` is a
contactomorphism of neighbourhood germs inducing multiplication by `c` on the contact lines along
`Λ`. Neither compactness of `Λ` nor closedness of `ι(Λ)` or `ι'(Λ')` is needed. -/
theorem exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_of_isLegendrianImmersion [Nonempty Λ]
    (ι : SmoothEmbedding I J ∞ Λ M) (hι : IsLegendrianImmersion I α.kerDistribution ι)
    (ι' : SmoothEmbedding I' J' ∞ Λ' M') (hι' : IsLegendrianImmersion I' α'.kerDistribution ι')
    (ψ : Λ ≃ₘ⟮I, I'⟯ Λ') {c : Λ → ℝ} (hc : ContMDiff I 𝓘(ℝ) ∞ c) (hc₀ : ∀ q, c q ≠ 0) :
    ∃ Φ : PartialDiffeomorph J J' M M' ∞, range ι ⊆ Φ.source ∧ ⇑Φ ∘ ι = ι' ∘ ψ ∧
      ∃ h : M → ℝ, (∀ q, h (ι q) = c q) ∧ MapsTo h Φ.source (range c) ∧
        ∀ x ∈ Φ.source, TauCeti.mpullback J J' Φ α'.val x = h x • α.val x := by
  have : Nonempty Λ' := ⟨ψ (Classical.arbitrary Λ)⟩
  -- The strict neighbourhood models of `ι` and `ι'` in the one-jet spaces.
  obtain ⟨φ, hsrc, hval, hφ⟩ := ι.exists_partialDiffeomorph_mpullback_eq_contactization hι
  obtain ⟨φ', hsrc', hval', hφ'⟩ := ι'.exists_partialDiffeomorph_mpullback_eq_contactization hι'
  -- The rescaling of the contact line by `c`, followed by the one-jet lift of `ψ`.
  obtain ⟨D, hD₀, hD⟩ := Diffeomorph.exists_diffeomorph_mpullback_contactization_eq_smul ψ hc hc₀
  -- The comparison map `Φ = φ' ∘ D ∘ φ⁻¹`, defined near `ι(Λ)`.
  have hsymm (q : Λ) : φ.symm (ι q) =
      (zeroSection (E →L[ℝ] ℝ) (fun x : Λ ↦ TangentSpace I x →L[ℝ] ℝ) q, 0) := by
    rw [← hval q]
    exact φ.left_inv (hsrc q)
  have hmem (q : Λ) : ι q ∈ (φ.symm.trans (D.toPartialDiffeomorph.trans φ')).source := by
    rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.trans_source]
    refine ⟨hval q ▸ φ.map_source (hsrc q), by simp, ?_⟩
    rw [mem_preimage, Diffeomorph.coe_toPartialDiffeomorph, hsymm, hD₀]
    exact hsrc' (ψ q)
  refine ⟨φ.symm.trans (D.toPartialDiffeomorph.trans φ'), range_subset_iff.2 hmem,
    funext fun q ↦ ?_, fun x ↦ c (φ.symm x).1.proj,
    fun q ↦ by beta_reduce; rw [hsymm, zeroSection_proj], fun _ _ ↦ mem_range_self _,
    fun x hx ↦ mpullback_symm_trans_trans_apply φ φ' D hφ hφ' hD hx⟩
  rw [Function.comp_apply, PartialDiffeomorph.coe_trans, PartialDiffeomorph.coe_trans,
    Diffeomorph.coe_toPartialDiffeomorph, Function.comp_apply, Function.comp_apply, hsymm, hD₀,
    hval', Function.comp_apply]

/-- **Strict contactomorphisms of Legendrian neighbourhood germs.** Let `α` and `α'` be contact
forms on Hausdorff second-countable manifolds `M` and `M'`, and let `ι : Λ → M` and `ι' : Λ' → M'`
be smooth embeddings, `Λ` nonempty, which are Legendrian for `ker α` and `ker α'`. Then every
diffeomorphism `ψ : Λ → Λ'` extends to a partial diffeomorphism `Φ` from `M` to `M'` whose source
contains `ι(Λ)`, with `Φ ∘ ι = ι' ∘ ψ` and `Φ^* α' = α` on its source. So any two Legendrian
embeddings of the same manifold have strictly contactomorphic neighbourhood germs. -/
theorem exists_partialDiffeomorph_comp_eq_mpullback_eq_of_isLegendrianImmersion [Nonempty Λ]
    (ι : SmoothEmbedding I J ∞ Λ M) (hι : IsLegendrianImmersion I α.kerDistribution ι)
    (ι' : SmoothEmbedding I' J' ∞ Λ' M') (hι' : IsLegendrianImmersion I' α'.kerDistribution ι')
    (ψ : Λ ≃ₘ⟮I, I'⟯ Λ') :
    ∃ Φ : PartialDiffeomorph J J' M M' ∞, range ι ⊆ Φ.source ∧ ⇑Φ ∘ ι = ι' ∘ ψ ∧
      ∀ x ∈ Φ.source, TauCeti.mpullback J J' Φ α'.val x = α.val x := by
  obtain ⟨Φ, hsrc, hΦ, h, -, hh, hpull⟩ :=
    exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_of_isLegendrianImmersion ι hι ι' hι' ψ
      contMDiff_const fun _ ↦ one_ne_zero
  refine ⟨Φ, hsrc, hΦ, fun x hx ↦ ?_⟩
  -- The multiplier takes only the value `1`.
  obtain ⟨_, hx1⟩ := hh hx
  rw [hpull x hx, ← hx1]
  exact one_smul ℝ _

end TauCeti.SmoothEmbedding
