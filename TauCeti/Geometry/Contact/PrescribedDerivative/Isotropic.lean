/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.PrescribedDerivative
import TauCeti.Geometry.Contact.Interpolation.Isotropic
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.TubularNeighborhood.PrescribedDifferential

/-!
# Contact neighbourhood germs of isotropic submanifolds with prescribed differential

Let `α` be a one-form on a manifold `M` and `β` a one-form on a manifold `N`, and let `i : Q → M`
be a smooth embedding with closed image which is isotropic for `α`, `i^* α = 0`, with `α` contact
along `i(Q)`. Let `g : Q → N` be a smooth map inducing the topology of `Q`, and let
`A q : T_{i q} M → T_{g q} N` be linear isomorphisms, smooth in tangent coordinates, with
`A q ∘ d i_q = d g_q`, which carry the first-order data of `β` to those of `α` up to a positive
function `c`:

`β(A q v) = c q α(v)` for all `v`, and `dβ(A q v, A q w) = c q dα(v, w)` for `v, w ∈ ker α_{i q}`.

Then `g` extends to a partial diffeomorphism `φ` from a neighbourhood of `i(Q)`, `φ ∘ i = g`,
pulling `β` back to a positive multiple of `α` on its source and to `c q • α` at `i q`, whose
differential at `i q` **is** `A q` on the contact hyperplane `ker α_{i q}`
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_mfderiv_apply_eq`).
Neither `Q` nor `M` need be compact.

For an arbitrary embedding, the construction of
`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul` only controls the
map induced on the contact lines: there `A` is realized as the differential of a partial
diffeomorphism `Ψ` (`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_mfderiv_eq`), which is
then corrected by relative Gray stability on its source, and the Gray isotopy may act
nontrivially on the contact hyperplanes along `i(Q)`. For an isotropic embedding with closed image
the correction can be chosen with the identity as differential on the contact hyperplanes along
`i(Q)`
(`TauCeti.SmoothForm.exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_apply_eq_of_eq_smul`), so
the composite keeps the differential `A q` there. This correction step holds for any partial
diffeomorphism `Ψ` whose differential along `i(Q)` carries the first-order data of `β` to `c`
times those of `α` (`PartialDiffeomorph.exists_eqOn_mpullback_eq_smul_mfderiv_apply_eq`).

In particular `φ` induces on the conformal symplectic normal spaces of `i(Q)`, which are
subquotients of `ker α`, the same map as `A`. This is the step of the isotropic neighbourhood
theorem of contact geometry that realizes a prescribed map of conformal symplectic normal bundles
exactly, and not only up to homotopy.

## Main results

* `PartialDiffeomorph.exists_eqOn_mpullback_eq_smul_mfderiv_apply_eq`: a partial diffeomorphism
  carrying the first-order contact data of `β` to `c` times those of `α` along a closed isotropic
  embedding agrees along it with a partial diffeomorphism pulling `β` back to a positive multiple
  of `α`, with the same differential on the contact hyperplanes there.
* `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_mfderiv_apply_eq`:
  an identification of the first-order contact data along a closed isotropic embedding extends to
  a partial diffeomorphism pulling `β` back to a positive multiple of `α`, with the given
  differential on the contact hyperplanes along the submanifold.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the isotropic neighbourhood theorem, Theorem 2.5.8, and its proof).
* A. Weinstein, *Neighborhood classification of isotropic embeddings*, Journal of Differential
  Geometry 16 (1981), 125–128.
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped Manifold Topology ContDiff

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {K : ModelWithCorners ℝ F G} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [IsManifold K ∞ N] {α : TauCeti.SmoothForm I M ℝ 1}
  {β : TauCeti.SmoothForm K N ℝ 1}
  {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]

namespace PartialDiffeomorph

open TauCeti

/-- On the source `U` of `Ψ`, Gray's isotopy from the restriction of `α` to that of `Ψ^* β`,
corrected to the identity on the contact hyperplanes along `i(Q)`. -/
private theorem exists_partialDiffeomorph_opens_source_mfderiv_apply_eq
    (Ψ : PartialDiffeomorph I K M N ∞) (i : SmoothEmbedding J I ∞ Q M) (hi : IsClosed (range i))
    (hiso : ∀ q t, α.val (i q) ![mfderiv J I i q t] = 0) (hsrc : ∀ q, i q ∈ Ψ.source)
    {c : Q → ℝ} (hα : ∀ q, IsContactFormAt α.val (i q)) (hc : ∀ q, 0 < c q)
    (hβ : ∀ q (v : TangentSpace I (i q)),
      β.val (Ψ (i q)) ![mfderiv I K Ψ (i q) v] = c q * α.val (i q) ![v])
    (hdβ : ∀ q, ∀ v ∈ RoughForm.ker α.val (i q), ∀ w ∈ RoughForm.ker α.val (i q),
      mextDeriv β.val (Ψ (i q)) ![mfderiv I K Ψ (i q) v, mfderiv I K Ψ (i q) w] =
        c q * mextDeriv α.val (i q) ![v, w]) :
    ∃ Θ : PartialDiffeomorph I I (⟨Ψ.source, Ψ.open_source⟩ : Opens M)
        (⟨Ψ.source, Ψ.open_source⟩ : Opens M) ∞,
      Subtype.val ⁻¹' range i ⊆ Θ.source ∧ (∀ y ∈ Subtype.val ⁻¹' range i, Θ y = y) ∧
      (∀ y ∈ Θ.source, ∃ h : ℝ, 0 < h ∧ TauCeti.mpullback I I Θ
        (TauCeti.mpullback I I Subtype.val (TauCeti.mpullback I K Ψ β.val)) y = h • α.val y) ∧
      ∀ q (y : (⟨Ψ.source, Ψ.open_source⟩ : Opens M)), (y : M) = i q → TauCeti.mpullback I I Θ
        (TauCeti.mpullback I I Subtype.val (TauCeti.mpullback I K Ψ β.val)) y = c q • α.val y ∧
          ∀ v ∈ RoughForm.ker α.val y, mfderiv I I Θ y v = v := by
  -- Compare the restriction `α₀` of `α` with `α₁ = Ψ^* β`, along the corestriction `iU` of `i`.
  set U : Opens M := ⟨Ψ.source, Ψ.open_source⟩
  have hΨU : ContMDiff I K ∞ (Ψ ∘ (Subtype.val : U → M)) :=
    Ψ.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun z ↦ z.property
  set α₀ := SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal α
  set α₁ := SmoothForm.mpullback _ hΨU β
  have hα₀ (y : U) : α₀.val y = α.val y := SmoothForm.coe_mpullback_subtype_val_apply α y
  -- As rough forms on `U`, `α₁` is the restriction of the rough form `Ψ^* β` on `M`.
  have hα₁ : α₁.val = mpullback I I (Subtype.val : U → M) (mpullback I K Ψ β.val) :=
    funext fun z ↦ (SmoothForm.coe_mpullback_comp_subtypeVal_apply hΨU β z).trans
      (mpullback_subtype_val_apply _ z).symm
  set iU := i.codRestrict U hsrc
  have hiU (q : Q) : (iU q : M) = i q := i.val_codRestrict_apply U _ q
  have hα₀i (q : Q) : α₀.val (iU q) = α.val (i q) := (hα₀ _).trans (by rw [hiU])
  have hdi (q : Q) (t : TangentSpace J q) : mfderiv J I iU q t = mfderiv J I i q t := by
    rw [← Manifold.mfderiv_subtype_val_comp_apply, SmoothEmbedding.val_comp_codRestrict]
  have hpre : Subtype.val ⁻¹' range i = range iU := by
    ext y
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, Subtype.ext ((hiU q).trans hq)⟩,
      fun ⟨q, hq⟩ ↦ ⟨q, (hiU q).symm.trans (congrArg Subtype.val hq)⟩⟩
  obtain ⟨Θ, hΘs, -, hΘfix, hΘ, hΘc, hΘd⟩ :=
    SmoothForm.exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_apply_eq_of_eq_smul
      (α₀ := α₀) (α₁ := α₁) iU (hpre ▸ hi.preimage continuous_subtypeVal)
      (fun q t ↦ by rw [hα₀i, hdi]; exact hiso q t)
      (fun q ↦ (SmoothForm.isContactFormAt_mpullback_subtype_val_iff α _).2 (hiU q ▸ hα q)) hc
      (fun q ↦ by
        rw [hα₁, mpullback_subtype_val_apply, hα₀i, hiU]
        ext u
        have hu : u = ![u 0] := funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl
        rw [hu, mpullback_apply_one]
        exact hβ q (u 0))
      fun q v hv w hw ↦ by
        rw [RoughForm.mem_ker, hα₀i] at hv hw
        rw [SmoothForm.mextDeriv_mpullback_comp_subtypeVal_apply_two,
          SmoothForm.mextDeriv_mpullback_apply_two]
        simp only [Manifold.mfderiv_subtype_val_apply]
        rw [hiU]
        exact hdβ q v (RoughForm.mem_ker.2 hv) w (RoughForm.mem_ker.2 hw)
  refine ⟨Θ, hpre ▸ hΘs, by rw [hpre]; rintro _ ⟨q, rfl⟩; exact hΘfix q, fun y hy ↦ ?_,
    fun q y hy ↦ ?_⟩
  · obtain ⟨h, hh, hΘy⟩ := hΘ y hy
    exact ⟨h, hh, hα₁ ▸ hΘy.trans (congrArg (h • ·) (hα₀ y))⟩
  · obtain rfl : y = iU q := Subtype.ext (hy.trans (hiU q).symm)
    refine ⟨hα₁ ▸ (hΘc q).trans (congrArg (c q • ·) (hα₀ _)), fun v hv ↦ hΘd q v ?_⟩
    exact RoughForm.mem_ker.2
      ((congrArg (fun T ↦ T ![v]) (hα₀ (iU q))).trans (RoughForm.mem_ker.1 hv))

/-- **Correcting a partial diffeomorphism along a closed isotropic submanifold, keeping its
differential on the contact hyperplanes.** Let `Ψ` be a partial diffeomorphism from `M` to `N`,
with `M` finite-dimensional, boundaryless, Hausdorff and second countable, and let
`i : Q → M` be a smooth embedding with closed image in the source of `Ψ`, isotropic for the
one-form `α`, `α(d i_q t) = 0`, with `α` contact along `i(Q)`. Let `c` be a positive function on
`Q` such that at every point `i q` the differential of `Ψ` carries the first-order data of `β` to
`c q` times those of `α`: `β(dΨ v) = c q α(v)` for every tangent vector `v`, and
`dβ(dΨ v, dΨ w) = c q dα(v, w)` for `v` and `w` in `ker α_{i q}`. Then there is a partial
diffeomorphism `φ` from `M` to `N` whose source contains `i(Q)`, which agrees with `Ψ` on `i(Q)`,
pulls `β` back to a positive multiple of `α` at every point of its source and to exactly
`c q • α` at `i q`, and whose differential at `i q` agrees with that of `Ψ` on `ker α_{i q}`. -/
theorem exists_eqOn_mpullback_eq_smul_mfderiv_apply_eq (Ψ : PartialDiffeomorph I K M N ∞)
    (i : SmoothEmbedding J I ∞ Q M) (hi : IsClosed (range i))
    (hiso : ∀ q t, α.val (i q) ![mfderiv J I i q t] = 0) (hsrc : ∀ q, i q ∈ Ψ.source)
    {c : Q → ℝ} (hα : ∀ q, IsContactFormAt α.val (i q)) (hc : ∀ q, 0 < c q)
    (hβ : ∀ q (v : TangentSpace I (i q)),
      β.val (Ψ (i q)) ![mfderiv I K Ψ (i q) v] = c q * α.val (i q) ![v])
    (hdβ : ∀ q, ∀ v ∈ RoughForm.ker α.val (i q), ∀ w ∈ RoughForm.ker α.val (i q),
      mextDeriv β.val (Ψ (i q)) ![mfderiv I K Ψ (i q) v, mfderiv I K Ψ (i q) w] =
        c q * mextDeriv α.val (i q) ![v, w]) :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ (∀ q, φ (i q) = Ψ (i q)) ∧
      (∀ x ∈ φ.source, ∃ h : ℝ, 0 < h ∧ TauCeti.mpullback I K φ β.val x = h • α.val x) ∧
      (∀ q, TauCeti.mpullback I K φ β.val (i q) = c q • α.val (i q)) ∧
      ∀ q, ∀ v ∈ RoughForm.ker α.val (i q), mfderiv I K φ (i q) v = mfderiv I K Ψ (i q) v := by
  obtain ⟨Θ, hΘs, hΘfix, hΘ, hΘi⟩ :=
    exists_partialDiffeomorph_opens_source_mfderiv_apply_eq Ψ i hi hiso hsrc hα hc hβ hdβ
  -- Read `Θ` in `M` as `Φ`, and correct `Ψ` to `φ = Ψ ∘ Φ`.
  obtain ⟨Φ, hΦs, -, hΦfix, hΦ⟩ := exists_partialDiffeomorph_mpullback_apply_eq_of_opens
    (K := range i) (by rintro _ ⟨q, rfl⟩; exact hsrc q) Θ hΘs hΘfix
  have hΦi (q : Q) : Φ (i q) = i q := hΦfix _ (mem_range_self q)
  -- At a point `x` of the source of `φ`, read at the point `y` of the source of `Ψ`, `φ` pulls
  -- forms back and differentiates as `Ψ ∘ Θ`.
  have hread {x : M} (hx : x ∈ (Φ.trans Ψ).source) : ∃ y ∈ Θ.source, (y : M) = x ∧
      TauCeti.mpullback I K (Φ.trans Ψ) β.val x = TauCeti.mpullback I I Θ
        (TauCeti.mpullback I I Subtype.val (TauCeti.mpullback I K Ψ β.val)) y ∧
      ∀ v, mfderiv I K (Φ.trans Ψ) x v = mfderiv I K Ψ (Φ x) (mfderiv I I Θ y v) := by
    rw [PartialDiffeomorph.trans_source] at hx
    obtain ⟨y, hy, rfl, hΦy, hΦd⟩ := hΦ _ hx.1
    have hΦx := Φ.mdifferentiableAt (by simp) hx.1
    have hΨx := Ψ.mdifferentiableAt (by simp) hx.2
    refine ⟨y, hy, rfl, ?_, fun v ↦ ?_⟩
    · rw [PartialDiffeomorph.coe_trans, mpullback_comp_at hΦx hΨx, hΦy]
    · rw [PartialDiffeomorph.coe_trans, mfderiv_comp _ hΨx hΦx, ContinuousLinearMap.comp_apply,
        hΦd]
  have hsrcφ : range i ⊆ (Φ.trans Ψ).source := by
    rintro _ ⟨q, rfl⟩
    rw [PartialDiffeomorph.trans_source]
    exact ⟨hΦs (mem_range_self q), by rw [mem_preimage, hΦi]; exact hsrc q⟩
  refine ⟨Φ.trans Ψ, hsrcφ, fun q ↦ by simp [hΦi], fun x hx ↦ ?_, fun q ↦ ?_, fun q v hv ↦ ?_⟩
  · obtain ⟨y, hy, rfl, hφy, -⟩ := hread hx
    exact (hΘ y hy).imp fun _ ↦ And.imp_right hφy.trans
  · obtain ⟨y, -, hy, hφy, -⟩ := hread (hsrcφ (mem_range_self q))
    exact hφy.trans (hy ▸ (hΘi q y hy).1)
  · obtain ⟨y, -, hy, -, hφd⟩ := hread (hsrcφ (mem_range_self q))
    rw [hφd, (hΘi q y hy).2 v (hy ▸ hv), hΦi]

end PartialDiffeomorph

namespace TauCeti.SmoothEmbedding

variable [Nonempty Q] [FiniteDimensional ℝ F] [K.Boundaryless] [T2Space N]
  [SecondCountableTopology N]

/-- **Contact neighbourhood germs of a closed isotropic submanifold with prescribed differential
on the contact hyperplanes.** Let `i : Q → M` be a smooth embedding of a nonempty manifold with
closed image, isotropic for the one-form `α`, `α(d i_q t) = 0`, with `α` contact along `i(Q)`, and
let `g : Q → N` be a smooth map inducing the topology of `Q`, where `Q`, `M` and `N` are
finite-dimensional, boundaryless, and `M` and `N` are Hausdorff and second countable. Let
`A q : T_{i q} M → T_{g q} N` be linear isomorphisms, smooth in tangent coordinates, with
`A q ∘ d i_q = d g_q`, and let `c` be a positive function on `Q` such that
`β(A q v) = c q α(v)` for every tangent vector `v` at `i q`, and `dβ(A q v, A q w) = c q dα(v, w)`
for `v` and `w` in `ker α_{i q}`. Then there is a partial diffeomorphism `φ` from `M` to `N` whose
source contains `i(Q)`, with `φ ∘ i = g`, which pulls `β` back to a positive multiple of `α` at
every point of its source and to exactly `c q • α` at `i q`, and whose differential at `i q` agrees
with `A q` on `ker α_{i q}`. No compactness is needed. -/
theorem exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_mfderiv_apply_eq
    (i : SmoothEmbedding J I ∞ Q M) (hi : IsClosed (range i))
    (hiso : ∀ q t, α.val (i q) ![mfderiv J I i q t] = 0)
    {g : Q → N} (hg : ContMDiff J K ∞ g) (hgi : Topology.IsInducing g)
    {A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q)}
    (hA : ∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i g A q) q)
    (hAinv : ∀ q, (A q).IsInvertible)
    (hAi : ∀ q, (A q).comp (mfderiv J I i q) = mfderiv J K g q) {c : Q → ℝ}
    (hα : ∀ q, IsContactFormAt α.val (i q)) (hc : ∀ q, 0 < c q)
    (hAβ : ∀ q (v : TangentSpace I (i q)), β.val (g q) ![A q v] = c q * α.val (i q) ![v])
    (hAdβ : ∀ q, ∀ v ∈ RoughForm.ker α.val (i q), ∀ w ∈ RoughForm.ker α.val (i q),
      mextDeriv β.val (g q) ![A q v, A q w] = c q * mextDeriv α.val (i q) ![v, w]) :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = g ∧
      (∀ x ∈ φ.source, ∃ h : ℝ, 0 < h ∧ TauCeti.mpullback I K φ β.val x = h • α.val x) ∧
      (∀ q, TauCeti.mpullback I K φ β.val (i q) = c q • α.val (i q)) ∧
      ∀ q, ∀ v ∈ RoughForm.ker α.val (i q), mfderiv I K φ (i q) v = A q v := by
  -- Realize `A` as the differential of a partial diffeomorphism `Ψ`, then correct `Ψ`.
  obtain ⟨Ψ, hsrc, -, -, hval, hd⟩ := i.exists_partialDiffeomorph_mfderiv_eq hg hgi hA hAinv hAi
    isOpen_univ (subset_univ _) isOpen_univ (subset_univ _)
  obtain rfl : g = Ψ ∘ i := funext fun q ↦ (hval q).symm
  obtain rfl : A = fun q ↦ mfderiv I K Ψ (i q) := funext fun q ↦ (hd q).symm
  obtain ⟨φ, hφs, hφΨ, hφ, hφc, hφd⟩ :=
    Ψ.exists_eqOn_mpullback_eq_smul_mfderiv_apply_eq i hi hiso (fun q ↦ hsrc (mem_range_self q)) hα
      hc hAβ hAdβ
  exact ⟨φ, hφs, funext hφΨ, hφ, hφc, hφd⟩

end TauCeti.SmoothEmbedding
