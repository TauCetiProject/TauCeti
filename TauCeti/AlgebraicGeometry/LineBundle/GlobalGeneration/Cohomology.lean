/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Copyright (c) 2026 The QPainleve contributors. All rights reserved. -/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.CanonicalSection
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Nonvanishing
import TauCeti.Topology.Sets.Opens
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Global generation from vanishing first cohomology

Let `B` and `M` be line bundles on a scheme `X`, and let `s` be a global section of `M`. Suppose
that `B` is globally generated, that `H¹(X, B) = 0`, and that some affine open `U` contains every
point at which `s` vanishes. Then `B ⊗ M` is globally generated.

Away from the zero locus of `s`, the sections `b ⊗ s` with `b` a global section of `B` generate.
At a zero `x` of `s`, a section `t` of `B ⊗ M` over the affine open `U` generates at `x`. On the
overlap of `U` with the nonvanishing locus `X_s` it is `c ⊗ s` for a section `c` of `B`, and by
the Mayer–Vietoris sequence for the cover of `X` by `U` and `X_s`, the vanishing of `H¹(X, B)`
writes `c` as a difference of sections over `U` and over `X_s`. Correcting `t` by the first one,
tensored with `s`, glues it to a global section; the correction vanishes at `x`, as `s` does.

This is the section-lifting step in the proof that line bundles of positive degree on an
integral projective curve are ample: there `s` vanishes at finitely many points, which a
projective scheme always contains in an affine open. It plays the role of the lifting lemma of
QPainleve (https://github.com/q-painleve-lean/QPainleve, file
`QPainleve/AlgebraicGeometry/IdealSheaf/Tensor/GlobalGeneration.lean`, Apache 2.0), which lifts
sections from the zero scheme of `s` instead.

For a closed subscheme `V(I)`, the vanishing of `H¹(X, M ⊗ I)` lets every section over `V(I)` of
the restriction of a line bundle `M` lift to a global section on `X`, whose nonvanishing locus meets
`V(I)` in that of the given section. When `I` cuts out an effective Cartier divisor `D`, the
sections of `M ⊗ I = M(-D)` multiplied by the canonical section of `𝒪(D)` generate `M` off `D`, so
that `M` is globally generated as soon as `M(-D)` and the restriction of `M` to `D` are. If the
restriction to `V(I)` is globally generated, for instance if `V(I)` is affine, each point of `V(I)`
has a section of it generating there. If `V(I)` is the union of a closed point `x` and the
complement of an affine open `U ∋ x`, some section of the restriction generates at `x` and vanishes
off `U`, and the nonvanishing locus of its lift is an affine open neighbourhood of `x`.

## Main results

* `InvertibleSheaf.isGloballyGenerated_tensorObj_of_subsingleton_cohomology_one`, in the
  namespace `TauCeti.AlgebraicGeometry`: the global generation statement above.
* `InvertibleSheaf.exists_preimage_nonvanishingLocus_eq_of_subsingleton_cohomology_one`:
  lifting a section from a closed subscheme, with control of the nonvanishing locus.
* `InvertibleSheaf.isGloballyGenerated_of_isEffectiveCartier`: global generation of `M` from that
  of `M(-D)` and of the restriction of `M` to `D`, when `H¹(X, M(-D)) = 0`.
* `InvertibleSheaf.exists_mem_nonvanishingLocus_of_subsingleton_cohomology_one`:
  lifting a section that generates at a point of a closed subscheme on which the restriction of the
  line bundle is globally generated.
* `InvertibleSheaf.exists_mem_nonvanishingLocus_of_subsingleton_cohomology_one_closedPoint`:
  the case of a closed point, with the ideal sheaf of its residue field.
* `InvertibleSheaf.exists_isAffineOpen_nonvanishingLocus_of_subsingleton_cohomology_one`:
  for a closed point `x` of an affine open `U`, a section that does not vanish at `x` and whose
  nonvanishing locus is contained in `U`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Chapter III, §4.
* [The Stacks Project, Lemma 33.44.16](https://stacks.math.columbia.edu/tag/0B5X), whose proof
  uses the same twisting argument.
* [The Stacks Project, Lemma 30.3.1](https://stacks.math.columbia.edu/tag/01XF), whose proof lifts
  a function from the closed subset `{x} ∪ (X \ U)`.
* The closed subscheme argument and its case of a closed point are adapted from
  [QPainleve's ampleness criterion](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Cohomology/AmpleCriterion.lean)
  (Apache-2.0), following [The Stacks Project, Tag 0B5P](https://stacks.math.columbia.edu/tag/0B5P).
* Global generation from an effective Cartier divisor, by lifting sections on the divisor and
  twisting by its canonical section off it, follows `eventually_isGloballyGenerated_of_isAmple` in
  [QPainleve's global generation from an ample Cartier restriction](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/EffectiveCartierDivisor/GlobalGeneration.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry.Scheme.Modules _root_.TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- **Lifting sections from a closed subscheme.** Let `M` be a line bundle and `I` an ideal sheaf
with `H¹(X, M ⊗ I) = 0`. For every global section `g` of the restriction of `M` to `V(I)` there is
a global section `z` of `M` whose nonvanishing locus meets `V(I)` in that of `g`. -/
theorem exists_preimage_nonvanishingLocus_eq_of_subsingleton_cohomology_one (M : InvertibleSheaf X)
    (I : X.IdealSheafData) (hvan : Subsingleton (Cohomology (M.obj ⊗ I.sheaf) 1))
    (g : Γ(((pullback I.subschemeι).obj M).obj, ⊤)) :
    ∃ z : Γ(M.obj, ⊤), I.subschemeι ⁻¹ᵁ M.obj.nonvanishingLocus z =
      ((pullback I.subschemeι).obj M).obj.nonvanishingLocus g := by
  -- Both hvan and the resulting surjectivity statement use that
  -- ((toFiniteLocallyFree X).obj M).obj is definitionally M.obj.
  exact I.subschemeι.exists_preimage_nonvanishingLocus_eq_of_surjective_pullbackSectionsLE M
    (I.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one
      ((toFiniteLocallyFree X).obj M) hvan) g

/-- **Sections nonvanishing along a closed subscheme.** Let `M` be a line bundle and `I` an ideal
sheaf such that the restriction of `M` to `V(I)` is globally generated, as it is when `V(I)` is
affine. If `H¹(X, M ⊗ I) = 0`, then every point of `V(I)` lies in the nonvanishing locus of a
global section of `M`: a section of the restriction not vanishing there lifts to `X`. -/
theorem exists_mem_nonvanishingLocus_of_subsingleton_cohomology_one (M : InvertibleSheaf X)
    (I : X.IdealSheafData) (hgen : ((pullback I.subschemeι).obj M).IsGloballyGenerated)
    (hvan : Subsingleton (Cohomology (M.obj ⊗ I.sheaf) 1)) {x : X} (hx : x ∈ I.support) :
    ∃ z : Γ(M.obj, ⊤), x ∈ M.obj.nonvanishingLocus z := by
  obtain ⟨y, rfl⟩ : x ∈ Set.range I.subschemeι := by rwa [I.range_subschemeι]
  -- A section of the restriction of `M` to `V(I)` not vanishing at `y` ...
  obtain ⟨t, ht⟩ := isGloballyGenerated_iff.mp hgen y
  -- ... lifts to a global section `z` of `M`, as `H¹(X, M ⊗ I) = 0`.
  obtain ⟨z, hz⟩ := M.exists_preimage_nonvanishingLocus_eq_of_subsingleton_cohomology_one I hvan t
  exact ⟨z, hz.ge ht⟩

/-- **Global generation is tested on an effective Cartier divisor.** Let `M` be a line bundle on
`X` and `I = 𝒪(-D)` the ideal sheaf of an effective Cartier divisor `D`, such that `M(-D)` is
globally generated and `H¹(X, M(-D)) = 0`. If the restriction of `M` to `D` is globally generated,
then so is `M`. -/
theorem isGloballyGenerated_of_isEffectiveCartier (M : InvertibleSheaf X) {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hvan : Subsingleton (Cohomology (M.obj ⊗ I.sheaf) 1))
    (hgen : (M ⊗ hI.toInvertibleSheaf).IsGloballyGenerated)
    (hD : ((pullback I.subschemeι).obj M).IsGloballyGenerated) : M.IsGloballyGenerated := by
  rw [isGloballyGenerated_iff] at hgen ⊢
  intro x
  by_cases hx : x ∈ I.support
  · -- On `D`, lift a section of the restriction.
    exact M.exists_mem_nonvanishingLocus_of_subsingleton_cohomology_one I hD hvan hx
  · -- Off `D`, multiply a section of `M(-D)` by the canonical section of `𝒪(D)`.
    obtain ⟨s, hs⟩ := hgen x
    obtain ⟨z, hz⟩ := hI.exists_nonvanishingLocus_eq_inf_support_compl
      (L := M ⊗ hI.toInvertibleSheaf) (M := M) one_pos
      (by rw [LineBundleClass.mk_tensorObj, pow_one, mul_inv_cancel_right]) s
    exact ⟨z, hz.ge ⟨hs, hx⟩⟩

/-- **Sections nonvanishing at a closed point.** Let `M` be a line bundle and `x` a closed point of
`X`, with ideal sheaf `𝔪ₓ = (X.fromSpecResidueField x).ker`. If `H¹(X, M ⊗ 𝔪ₓ) = 0`, then `x` lies
in the nonvanishing locus of a global section of `M`. -/
theorem exists_mem_nonvanishingLocus_of_subsingleton_cohomology_one_closedPoint
    (M : InvertibleSheaf X) {x : X} (hx : IsClosed ({x} : Set X))
    (hvan : Subsingleton (Cohomology (M.obj ⊗ (X.fromSpecResidueField x).ker.sheaf) 1)) :
    ∃ z : Γ(M.obj, ⊤), x ∈ M.obj.nonvanishingLocus z := by
  -- The closed subscheme cut out by `𝔪ₓ` is the affine scheme `Spec κ(x)`, with support `{x}`.
  have : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have : IsAffine (X.fromSpecResidueField x).ker.subscheme :=
    IsAffine.of_isIso (asIso (X.fromSpecResidueField x).toImage).inv
  refine M.exists_mem_nonvanishingLocus_of_subsingleton_cohomology_one _
    (isGloballyGenerated_of_isAffine _) hvan ?_
  rw [← SetLike.mem_coe, Scheme.support_ker_fromSpecResidueField_of_isClosed hx]
  exact Set.mem_singleton x

/-- **Sections with small affine nonvanishing locus.** Let `x` be a closed point of an affine open
`U`, and let `I` be an ideal sheaf whose support is `{x} ∪ (X \ U)`. If `H¹(X, M ⊗ I) = 0` for a
line bundle `M`, then `M` has a global section that does not vanish at `x` and whose nonvanishing
locus is contained in `U`; in particular that locus is affine. -/
theorem exists_isAffineOpen_nonvanishingLocus_of_subsingleton_cohomology_one
    (M : InvertibleSheaf X) {x : X} (hx : IsClosed ({x} : Set X)) {U : X.Opens}
    (hU : IsAffineOpen U) (hxU : x ∈ U) (I : X.IdealSheafData)
    (hI : (I.support : Set X) = insert x (U : Set X)ᶜ)
    (hvan : Subsingleton (Cohomology (M.obj ⊗ I.sheaf) 1)) :
    ∃ z : Γ(M.obj, ⊤), x ∈ M.obj.nonvanishingLocus z ∧ M.obj.nonvanishingLocus z ≤ U ∧
      IsAffineOpen (M.obj.nonvanishingLocus z) := by
  let ι := I.subschemeι
  have hrange : Set.range ι = insert x (U : Set X)ᶜ := by rw [I.range_subschemeι, hI]
  obtain ⟨y, hy⟩ : x ∈ Set.range ι := hrange ▸ Set.mem_insert x _
  -- The subscheme `V(I)` is the disjoint union of the point over `x` and the part off `U`.
  have hcompl : IsCompl (ι ⁻¹ᵁ U) (ι ⁻¹ᵁ ⟨{x}ᶜ, hx.isOpen_compl⟩) :=
    (Opens.isCompl_comap_iff _ _).mpr <| hrange ▸
      ⟨fun v hv ↦ hv.elim (.inl <| · ▸ hxU) fun hvU ↦ .inr (ne_of_mem_of_not_mem hxU hvU).symm,
        Set.disjoint_left.mpr fun v hv hvUx ↦ hv.elim (hvUx.2 ·) (· hvUx.1)⟩
  obtain ⟨g, hyg, hgU⟩ := exists_mem_nonvanishingLocus_le_of_isCompl
    ((pullback ι).obj M).obj (hU.preimage ι) hcompl (ι.mem_preimage.mpr (hy ▸ hxU))
  -- Lift the section that generates at `x` and vanishes off `U`.
  obtain ⟨z, hz⟩ := M.exists_preimage_nonvanishingLocus_eq_of_subsingleton_cohomology_one I hvan g
  have hzU : M.obj.nonvanishingLocus z ≤ U := fun w hw ↦ by
    by_contra hwU
    obtain ⟨v, rfl⟩ : w ∈ Set.range ι := hrange ▸ Set.mem_insert_of_mem x hwU
    exact hwU (hgU (hz.le hw))
  exact ⟨z, hy ▸ hz.ge hyg, hzU,
    inf_eq_right.mpr hzU ▸ hU.inf_nonvanishingLocus le_top z⟩

/-- At a zero `x` of `s` in the affine open `U`, a section of `B ⊗ M` over `U` generating at `x`
is corrected by a section vanishing at `x` so that it extends to a global section. -/
private theorem exists_mem_nonvanishingLocus_tensorObj_of_notMem {B M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X B]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [Subsingleton (Cohomology B 1)] (s : Γ(M, ⊤)) {U : X.Opens} (hU : IsAffineOpen U)
    (hUs : U ⊔ M.nonvanishingLocus s = ⊤) {x : X} (hxU : x ∈ U)
    (hxs : x ∉ M.nonvanishingLocus s) :
    ∃ g : Γ(B ⊗ M, ⊤), x ∈ (B ⊗ M).nonvanishingLocus g := by
  -- Take a section `t` over the affine open `U` generating at `x`.
  obtain ⟨t, ht⟩ := exists_mem_nonvanishingLocus_of_isAffineOpen (B ⊗ M) hU hxU
  set V := M.nonvanishingLocus s
  let iU : U ⟶ ⊤ := homOfLE le_top
  let iV : V ⟶ ⊤ := homOfLE le_top
  let pU : U ⊓ V ⟶ U := homOfLE inf_le_left
  let pV : U ⊓ V ⟶ V := homOfLE inf_le_right
  -- On `U ∩ X_s` the section `s` is a basis, so `t = c ⊗ s` there.
  have hsW : U ⊓ V ≤ M.nonvanishingLocus (M.presheaf.map (pU ≫ iU).op s) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl inf_le_right
  obtain ⟨c, hc⟩ := (bijective_tmulRight B _ fun W i ↦ by
    simpa only [Category.comp_id] using (le_nonvanishingLocus_iff _ (𝟙 _)).mp hsW W i).2
      ((B ⊗ M).presheaf.map pU.op t)
  -- Since `H¹(X, B) = 0`, `c = a - b` with `a` over `U` and `b` over `X_s`.
  obtain ⟨a, b, hab⟩ := exists_sub_eq_of_subsingleton_cohomology_one B U V hUs c
  -- The sections `t - a ⊗ s` over `U` and `-(b ⊗ s)` over `X_s` agree on `U ∩ X_s`.
  let tU := t - tmulRight B (M.presheaf.map iU.op s) a
  let tV := -tmulRight B (M.presheaf.map iV.op s) b
  have hglue : (B ⊗ M).presheaf.map pU.op tU = (B ⊗ M).presheaf.map pV.op tV := by
    simp only [tU, tV, map_sub, map_neg, map_tmulRight, ← Functor.map_comp_apply, ← op_comp]
    rw [← hc, ← hab, map_sub, Subsingleton.elim (pU ≫ iU) (pV ≫ iV)]
    abel
  obtain ⟨g, ⟨hgU, -⟩, -⟩ := (B ⊗ M).isSheaf.existsUnique_gluing_sup tU tV hglue
  let g' := (B ⊗ M).presheaf.map (homOfLE hUs.ge).op g
  refine ⟨g', ?_⟩
  -- On `U`, the glued section is `t - a ⊗ s`, which generates at `x` since `a ⊗ s` vanishes there.
  have hg'U : (B ⊗ M).presheaf.map iU.op g' = tU := by
    rw [← hgU, ← Functor.map_comp_apply, ← op_comp,
      Subsingleton.elim (iU ≫ homOfLE hUs.ge) (homOfLE le_sup_left)]
  have hx : x ∈ (B ⊗ M).nonvanishingLocus ((B ⊗ M).presheaf.map iU.op g') := by
    rw [hg'U]
    refine mem_nonvanishingLocus_sub ht fun h ↦ hxs ?_
    rw [nonvanishingLocus_tmulRight, nonvanishingLocus_map] at h
    exact h.2.2
  rw [nonvanishingLocus_map] at hx
  exact hx.2

/-- **Twisting by a section with an affine neighbourhood of its zeros.** Let `B` and `M` be line
bundles on `X` with `B` globally generated and `H¹(X, B) = 0`, and let `s` be a global section
of `M`. If an affine open `U` contains every point at which `s` vanishes, that is,
`U ∪ X_s = X`, then `B ⊗ M` is globally generated. -/
theorem isGloballyGenerated_tensorObj_of_subsingleton_cohomology_one {B M : InvertibleSheaf X}
    (hB : B.IsGloballyGenerated) [Subsingleton (Cohomology B.obj 1)] (s : Γ(M.obj, ⊤))
    {U : X.Opens} (hU : IsAffineOpen U) (hUs : U ⊔ M.obj.nonvanishingLocus s = ⊤) :
    (B ⊗ M).IsGloballyGenerated := by
  -- The underlying sheaf of `B ⊗ M` is `B.obj ⊗ M.obj` (`ObjectProperty.tensorObj_obj`).
  suffices H : ∀ x : X, ∃ g : Γ(B.obj ⊗ M.obj, ⊤), x ∈ (B.obj ⊗ M.obj).nonvanishingLocus g from
    isGloballyGenerated_iff.mpr H
  intro x
  -- Off the zero locus of `s`, a section `b ⊗ s` with `b` generating `B` at `x` works.
  by_cases hxs : x ∈ M.obj.nonvanishingLocus s
  · obtain ⟨b, hb⟩ := isGloballyGenerated_iff.mp hB x
    exact ⟨tmulRight B.obj s b, by rw [nonvanishingLocus_tmulRight]; exact ⟨hb, hxs⟩⟩
  have hx : x ∈ U ⊔ M.obj.nonvanishingLocus s := by rw [hUs]; exact Opens.mem_top x
  exact exists_mem_nonvanishingLocus_tensorObj_of_notMem s hU hUs
    ((Opens.mem_sup.mp hx).resolve_right hxs) hxs

end TauCeti.AlgebraicGeometry.InvertibleSheaf
