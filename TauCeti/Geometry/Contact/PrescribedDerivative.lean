/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Interpolation
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Contact.Contactomorphism
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.TubularNeighborhood.PrescribedDifferential

/-!
# Contact neighbourhood germs with prescribed first-order data

Let `α` be a one-form on a manifold `M` and `β` a one-form on a manifold `N`. This file shows that
a partial diffeomorphism between neighbourhoods of two submanifolds which pulls `β` back to a
positive multiple of `α` can be built from its first-order data along them, without any isotropy
or compactness assumption.

**Correcting a partial diffeomorphism.** Let `Ψ` be a partial diffeomorphism from `M` to `N`, and
let `S` be a set of points of its source at which `α` is contact. Suppose that at every `x ∈ S`
the differential of `Ψ` carries the first-order data of `β` to those of `α` up to a positive
factor `c x`:

`β(dΨ v) = c x α(v)` for all `v`, and `dβ(dΨ v, dΨ w) = c x dα(v, w)` for `v, w ∈ ker α_x`.

Then `Ψ` can be corrected to a partial diffeomorphism `φ` which agrees with `Ψ` on `S` and pulls
`β` back to a positive multiple of `α` on its source, so that its differential carries `ker α` to
`ker β` and the coorientation given by `α` to the one given by `β`
(`PartialDiffeomorph.exists_eqOn_mpullback_eq_smul`). At the points `x` of `S` the multiple is
exactly `c x`, so `φ` induces multiplication by `c` on the contact lines along `S`. On the source
of `Ψ` the forms `α` and `Ψ^* β` agree to first order on the contact hyperplanes along `S` up to
the factor `c`
(`TauCeti.SmoothForm.coe_mpullback_comp_subtypeVal_apply_eq_smul` and
`TauCeti.SmoothForm.mextDeriv_mpullback_comp_subtypeVal_apply_two_eq_mul`), so relative Gray
stability for such forms
(`TauCeti.SmoothForm.exists_partialDiffeomorph_mpullback_eq_smul_of_eq_smul`) gives a partial
diffeomorphism `Θ` fixing `S` with `Θ^* Ψ^* β` a positive multiple of `α`, and `φ = Ψ ∘ Θ`.
Conversely, if a partial diffeomorphism pulls `β` back to `h α` for a pointwise multiplier `h`, then
at each point where `α` is contact its differential satisfies the second condition with the factor
`h` (`PartialDiffeomorph.mextDeriv_mfderiv_eq_mul_of_mpullback_eq_smul`, in
`TauCeti.Geometry.Contact.Contactomorphism`).

**Prescribed first-order data along an embedding.** Let `i : Q → M` be a smooth embedding and
`g : Q → N` a smooth map inducing the topology of `Q`, and let `A q : T_{i q} M → T_{g q} N` be
linear isomorphisms, smooth in tangent coordinates, extending the differential of `g` along `i`,
`A q ∘ d i_q = d g_q`. If `α` is contact along `i(Q)` and, for a positive function `c` on `Q`,

`β(A q v) = c q α(v)` for all `v`, and `dβ(A q v, A q w) = c q dα(v, w)` for `v, w ∈ ker α_{i q}`,

then there is a partial diffeomorphism `φ` from a neighbourhood of `i(Q)` with `φ ∘ i = g` which
pulls `β` back to a positive multiple of `α` on its source, and to exactly `c q • α` at `i q`
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul`). The data `A` are
first realized as the differential of a partial diffeomorphism `Ψ` with `Ψ ∘ i = g`
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_mfderiv_eq`), which is then corrected as above.
The factor `c` is the identification of the contact lines `TM / ker α` and `TN / ker β` along the
submanifolds read in the trivializations given by `α` and `β`, and the second condition says that
`A` is conformally symplectic for the Levi forms with respect to it. This is the step of the
isotropic neighbourhood theorem that turns an identification of the full first-order data along
the submanifolds into a germ of partial diffeomorphisms pulling `β` back to a positive multiple of
`α`. Neither `M`, `N` nor `Q` need be compact, and `i(Q)` need not be isotropic. These conditions
are also necessary, with `A q = dφ_{i q}`, so for each `c` they characterize the maps `g` that
extend to such a `φ` with multiplier `c q` at `i q`
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_iff`). The map `φ`
is not claimed to have differential `A` along `i(Q)`.

## Main results

* `PartialDiffeomorph.exists_eqOn_mpullback_eq_smul`: a partial diffeomorphism whose differential
  carries the first-order contact data of `β` to those of `α` along `S`, up to a positive factor
  `c`, agrees on `S` with a partial diffeomorphism from a neighbourhood of `S` pulling `β` back to a
  positive multiple of `α`, which is `c` along `S`.
* `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul`: an identification
  of the first-order contact data along an embedded submanifold, over a map `g`, extends `g` to a
  partial diffeomorphism from a neighbourhood of the submanifold pulling `β` back to a positive
  multiple of `α`, which induces the given factor `c` on the contact lines along the submanifold.
* `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_iff`: for each `c`,
  the maps `g` admitting such an extension are characterized by these first-order data.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Theorem 2.2.2 (Gray stability) and Section 2.5 (neighbourhood theorems; the isotropic
  neighbourhood theorem compares two contact structures after identifying their first-order data
  along the submanifold).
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

variable [IsManifold I ∞ M] [IsManifold K ∞ N] {α : TauCeti.SmoothForm I M ℝ 1}
  {β : TauCeti.SmoothForm K N ℝ 1}

namespace TauCeti.SmoothForm

/-- **First-order data on an open subset: the values.** Let `f : M → N` be smooth on an open
subset `U` of `M`, and let `y ∈ U` with `β(df_y v) = c α(v)` for every tangent vector `v`. Then
the pullback of `β` along the restriction of `f` to `U` is `c` times the restriction of `α`
at `y`. -/
theorem coe_mpullback_comp_subtypeVal_apply_eq_smul {U : Opens M} {f : M → N}
    (hf : ContMDiff I K ∞ (f ∘ (Subtype.val : U → M))) {y : U} {c : ℝ}
    (h : ∀ v : TangentSpace I (y : M), β.val (f y) ![mfderiv I K f y v] = c * α.val y ![v]) :
    (mpullback _ hf β).val y =
      c • (mpullback (Subtype.val : U → M) contMDiff_subtypeVal α).val y := by
  rw [coe_mpullback_comp_subtypeVal_apply, coe_mpullback_subtype_val_apply]
  ext u
  have hu : u = ![u 0] := funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl
  rw [hu, TauCeti.mpullback_apply_one, h]
  -- Both sides are `c * α_y (u 0)`, read on the tangent spaces of `U` and of `M`.
  rfl

/-- **First-order data on an open subset: the exterior derivatives.** Let `f : M → N` be smooth on
an open subset `U` of `M`, and let `y ∈ U` with `dβ(df_y v, df_y w) = c dα(v, w)` for `v` and `w`
in `ker α_y`. Then the same holds at `y` for the pullback of `β` along the restriction of `f` to
`U` and the restriction of `α`. -/
theorem mextDeriv_mpullback_comp_subtypeVal_apply_two_eq_mul {U : Opens M} {f : M → N}
    (hf : ContMDiff I K ∞ (f ∘ (Subtype.val : U → M))) {y : U} {c : ℝ}
    (h : ∀ v ∈ RoughForm.ker α.val y, ∀ w ∈ RoughForm.ker α.val y,
      mextDeriv β.val (f y) ![mfderiv I K f y v, mfderiv I K f y w] =
        c * mextDeriv α.val y ![v, w])
    {v w : TangentSpace I y}
    (hv : v ∈ RoughForm.ker (mpullback (Subtype.val : U → M) contMDiff_subtypeVal α).val y)
    (hw : w ∈ RoughForm.ker (mpullback (Subtype.val : U → M) contMDiff_subtypeVal α).val y) :
    mextDeriv (mpullback _ hf β).val y ![v, w] =
      c * mextDeriv (mpullback (Subtype.val : U → M) contMDiff_subtypeVal α).val y ![v, w] := by
  rw [RoughForm.mem_ker, coe_mpullback_subtype_val_apply] at hv hw
  rw [mextDeriv_mpullback_comp_subtypeVal_apply_two, mextDeriv_mpullback_apply_two]
  simpa only [Manifold.mfderiv_subtype_val_apply, Function.comp_apply] using
    h v (RoughForm.mem_ker.2 hv) w (RoughForm.mem_ker.2 hw)

end TauCeti.SmoothForm

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

namespace PartialDiffeomorph

open TauCeti

/-- **Correcting a partial diffeomorphism to a conformal pullback.** Let `Ψ` be a partial
diffeomorphism from `M` to `N`, with `M` finite-dimensional, boundaryless and Hausdorff, let `S` be
a set of points of its source at which the one-form `α` is contact, and let `c` be positive on `S`.
Suppose that at
every `x ∈ S` the differential of `Ψ` carries the first-order data of the one-form `β` to `c x`
times those of `α`: `β(dΨ v) = c x α(v)` for every tangent vector `v`, and
`dβ(dΨ v, dΨ w) = c x dα(v, w)` for `v` and `w` in `ker α_x`. Then there is a partial
diffeomorphism `φ` from `M` to `N` whose source contains `S`, which agrees with `Ψ` on `S` and
pulls `β` back to a positive multiple of `α` at every point of its source. Neither `S` nor `M` need
be compact. At every `x ∈ S`, `φ` pulls `β` back to exactly `c x • α`, so it induces
multiplication by `c x` on the contact lines, read in the trivializations given by `α` and `β`. -/
theorem exists_eqOn_mpullback_eq_smul (Ψ : PartialDiffeomorph I K M N ∞) {S : Set M}
    (hS : S ⊆ Ψ.source) {c : M → ℝ} (hα : ∀ x ∈ S, IsContactFormAt α.val x)
    (hc : ∀ x ∈ S, 0 < c x)
    (hβ : ∀ x ∈ S, ∀ v : TangentSpace I x,
      β.val (Ψ x) ![mfderiv I K Ψ x v] = c x * α.val x ![v])
    (hdβ : ∀ x ∈ S, ∀ v ∈ RoughForm.ker α.val x, ∀ w ∈ RoughForm.ker α.val x,
      mextDeriv β.val (Ψ x) ![mfderiv I K Ψ x v, mfderiv I K Ψ x w] =
        c x * mextDeriv α.val x ![v, w]) :
    ∃ φ : PartialDiffeomorph I K M N ∞, S ⊆ φ.source ∧ EqOn φ Ψ S ∧
      (∀ x ∈ φ.source, ∃ h : ℝ, 0 < h ∧ TauCeti.mpullback I K φ β.val x = h • α.val x) ∧
      ∀ x ∈ S, TauCeti.mpullback I K φ β.val x = c x • α.val x := by
  -- On the source `U` of `Ψ`, compare the restriction `α₀` of `α` with `α₁ = Ψ^* β`.
  let U : Opens M := ⟨Ψ.source, Ψ.open_source⟩
  have hΨU : ContMDiff I K ∞ (Ψ ∘ (Subtype.val : U → M)) :=
    Ψ.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun z ↦ z.property
  set α₀ := SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal α
  set α₁ := SmoothForm.mpullback _ hΨU β
  obtain ⟨Θ, hsrc, -, hfix, hΘ, hΘS⟩ :=
    SmoothForm.exists_partialDiffeomorph_mpullback_eq_smul_of_eq_smul (α₀ := α₀) (α₁ := α₁)
      (K := Subtype.val ⁻¹' S) (c := c ∘ Subtype.val)
      (fun z hz ↦ (SmoothForm.isContactFormAt_mpullback_subtype_val_iff α z).2 (hα z hz))
      (fun z hz ↦ hc z hz)
      (fun z hz ↦ SmoothForm.coe_mpullback_comp_subtypeVal_apply_eq_smul hΨU (hβ z hz))
      fun z hz _ hv _ hw ↦
        SmoothForm.mextDeriv_mpullback_comp_subtypeVal_apply_two_eq_mul hΨU (hdβ z hz) hv hw
  -- Read `Θ` in `M`, and correct `Ψ` to `φ = Ψ ∘ Θ`.
  obtain ⟨φ, hφS, hφΨ, hφ⟩ :=
    Ψ.exists_eqOn_mpullback_apply_eq_of_opens (by simp) hS Θ hsrc hfix
  -- A multiple of `α₀` on `U` read at `y` is the same multiple of `α` at `y`, since the pullback
  -- of `β` along `Ψ` restricted to `U` is `α₁`.
  have hread {x : M} {y : U} (hφy : TauCeti.mpullback I K φ β.val x =
      TauCeti.mpullback I I Θ (TauCeti.mpullback I K (Ψ ∘ (Subtype.val : U → M)) β.val) y)
      {h : ℝ} (hΘy : TauCeti.mpullback I I Θ α₁.val y = h • α₀.val y) :
      TauCeti.mpullback I K φ β.val x = h • α.val y := by
    rw [hφy, ← SmoothForm.coe_mpullback _ hΨU]
    exact hΘy.trans (congrArg (h • ·) (SmoothForm.coe_mpullback_subtype_val_apply α y))
  refine ⟨φ, hφS, hφΨ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨y, hy, rfl, hφy, -⟩ := hφ x hx
    obtain ⟨h, hh, hΘy⟩ := hΘ y hy
    exact ⟨h, hh, hread (hφy β.val) hΘy⟩
  · obtain ⟨y, -, rfl, hφy, -⟩ := hφ x (hφS hx)
    exact hread (hφy β.val) (hΘS y hx)

end PartialDiffeomorph

namespace TauCeti.SmoothEmbedding

variable {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q] [Nonempty Q]
  [FiniteDimensional ℝ F] [K.Boundaryless] [T2Space N]
  [SecondCountableTopology M] [SecondCountableTopology N]

/-- **Contact neighbourhood germs with prescribed first-order data.** Let `i : Q → M` be a smooth
embedding of a nonempty manifold and `g : Q → N` a smooth map inducing the topology of `Q`, where
`Q`, `M` and `N` are finite-dimensional, boundaryless, and `M` and `N` are Hausdorff and second
countable. Let `A q : T_{i q} M → T_{g q} N` be linear isomorphisms, smooth in tangent coordinates,
with `A q ∘ d i_q = d g_q`. Let the one-form `α` be contact along `i(Q)` and let `c` be a positive
function on `Q` such that `β(A q v) = c q α(v)` for every tangent vector `v` at `i q`, and
`dβ(A q v, A q w) = c q dα(v, w)` for `v` and `w` in `ker α_{i q}`. Then there is a partial
diffeomorphism `φ` from `M` to `N` whose source contains `i(Q)`, with `φ ∘ i = g`, which pulls `β`
back to a positive multiple of `α` at every point of its source, and to exactly `c q • α` at
`i q`. So `φ` induces multiplication by `c` on the contact lines along `i(Q)`, read in the
trivializations given by `α` and `β`. No compactness is needed. -/
theorem exists_partialDiffeomorph_comp_eq_mpullback_eq_smul (i : SmoothEmbedding J I ∞ Q M)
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
      ∀ q, TauCeti.mpullback I K φ β.val (i q) = c q • α.val (i q) := by
  -- Realize `A` as the differential of a partial diffeomorphism `Ψ`, then correct `Ψ`.
  obtain ⟨Ψ, hsrc, -, -, hval, hd⟩ := i.exists_partialDiffeomorph_mfderiv_eq hg hgi hA hAinv hAi
    isOpen_univ (subset_univ _) isOpen_univ (subset_univ _)
  obtain rfl : g = Ψ ∘ i := funext fun q ↦ (hval q).symm
  obtain rfl : A = fun q ↦ mfderiv I K Ψ (i q) := funext fun q ↦ (hd q).symm
  -- The factor `c`, read on the image of `i`.
  have hext (q : Q) : Function.extend i c 1 (i q) = c q :=
    i.isEmbedding.injective.extend_apply c 1 q
  obtain ⟨φ, hφS, hφΨ, hφ, hφc⟩ := Ψ.exists_eqOn_mpullback_eq_smul hsrc
    (c := Function.extend i c 1)
    (by rintro _ ⟨q, rfl⟩; exact hα q) (by rintro _ ⟨q, rfl⟩; rw [hext]; exact hc q)
    (by rintro _ ⟨q, rfl⟩ v; rw [hext]; exact hAβ q v)
    (by rintro _ ⟨q, rfl⟩ v hv w hw; rw [hext]; exact hAdβ q v hv w hw)
  exact ⟨φ, hφS, funext fun q ↦ hφΨ (mem_range_self q), hφ,
    fun q ↦ (hφc (i q) (mem_range_self q)).trans (by rw [hext])⟩

/-- **Contact neighbourhood germs extending a map, characterized.** Along a smooth embedding
`i : Q → M` of a nonempty manifold, with the one-form `α` contact along `i(Q)`, a map `g : Q → N`
extends to a partial diffeomorphism `φ` from a neighbourhood of `i(Q)`, `φ ∘ i = g`, pulling `β`
back to a positive multiple of `α` at every point of its source and to exactly `c q • α` at `i q`,
exactly when `c` is positive, `g` is smooth and induces the topology of `Q`, and the differential of
`g` extends along `i` to linear isomorphisms `A q : T_{i q} M → T_{g q} N`, smooth in tangent
coordinates, carrying the first-order data of `β` to `c` times those of `α`: `β(A q v) = c q α(v)`,
and `dβ(A q v, A q w) = c q dα(v, w)` for `v` and `w` in `ker α_{i q}`. For such a `φ`, one may take
`A q = d φ_{i q}`. -/
theorem exists_partialDiffeomorph_comp_eq_mpullback_eq_smul_iff (i : SmoothEmbedding J I ∞ Q M)
    {g : Q → N} (hα : ∀ q, IsContactFormAt α.val (i q)) {c : Q → ℝ} :
    (∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = g ∧
      (∀ x ∈ φ.source, ∃ h : ℝ, 0 < h ∧ TauCeti.mpullback I K φ β.val x = h • α.val x) ∧
      ∀ q, TauCeti.mpullback I K φ β.val (i q) = c q • α.val (i q)) ↔
      ContMDiff J K ∞ g ∧ Topology.IsInducing g ∧ (∀ q, 0 < c q) ∧
        ∃ A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q),
          (∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i g A q) q) ∧
          (∀ q, (A q).IsInvertible) ∧ (∀ q, (A q).comp (mfderiv J I i q) = mfderiv J K g q) ∧
          (∀ q (v : TangentSpace I (i q)), β.val (g q) ![A q v] = c q * α.val (i q) ![v]) ∧
          ∀ q, ∀ v ∈ RoughForm.ker α.val (i q), ∀ w ∈ RoughForm.ker α.val (i q),
            mextDeriv β.val (g q) ![A q v, A q w] = c q * mextDeriv α.val (i q) ![v, w] := by
  refine ⟨fun ⟨φ, hsrc, hφi, hφ, hcφ⟩ ↦ ?_, fun ⟨hg, hgi, hc, A, hA, hAinv, hAi, hAβ, hAdβ⟩ ↦
    i.exists_partialDiffeomorph_comp_eq_mpullback_eq_smul hg hgi hA hAinv hAi hα hc hAβ hAdβ⟩
  subst hφi
  have hiS (q : Q) : i q ∈ φ.source := hsrc (mem_range_self q)
  -- The factor `c q` is the positive multiplier at `i q`, as `α` does not vanish there.
  have hc (q : Q) : 0 < c q := by
    obtain ⟨h, hh, hφq⟩ := hφ (i q) (hiS q)
    rwa [← smul_left_injective ℝ (hα q).ne_zero ((hφq.symm.trans (hcφ q)))]
  -- The differential of `φ` along `i(Q)` as the data `A`.
  obtain ⟨hg, hgi, hA, hAinv, hAi⟩ := (i.exists_partialDiffeomorph_mfderiv_eq_iff
    (g := φ ∘ i) (A := fun q ↦ mfderiv I K φ (i q))).1 ⟨φ, hsrc, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨hg, hgi, hc, fun q ↦ mfderiv I K φ (i q), hA, hAinv, hAi, fun q v ↦ ?_,
    fun q v hv w hw ↦ φ.mextDeriv_mfderiv_eq_mul_of_mpullback_eq_smul
      (fun y hy ↦ (hφ y hy).imp fun _ h ↦ h.2) (hiS q) (hα q) (hcφ q) hv hw⟩
  rw [Function.comp_apply, ← mpullback_apply_one, hcφ q, _root_.smul_apply,
    smul_eq_mul]

end TauCeti.SmoothEmbedding
