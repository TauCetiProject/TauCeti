/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.LocalIndex
public import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import Mathlib.LinearAlgebra.Complex.Orientation
import TauCeti.AlgebraicTopology.Cohomology.Excision
import TauCeti.Analysis.Complex.Conformal.LocalIndex
import TauCeti.Topology.Homotopy.Affine

/-!
# The zero class of a complex function and its multiplicity law

Let `g : B → ℂ` be a continuous function on a space `B`, nonzero off a set `Z`. Then `g` is a map
of pairs `(B, B ∖ Z) ⟶ (ℂ, ℂ ∖ {0})`, and the **zero class** of `g`
(`ContinuousMap.zeroClass`) is the pull-back along it of the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)`
selected by the complex orientation of `ℂ`. It is a class of `H²(B, B ∖ Z; ℤ)` supported on `Z`.
Read as a section of the trivial complex line `B × ℂ`, `g` has this class as its relative Euler
class; more generally, the relative Euler class of a section of an oriented plane bundle is, in a
local trivialization, the zero class of its fibre coordinate
(`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomClass_eq_zeroClass_fiberCoord`). This
file proves the laws that make the zero class a cohomological count of the zeros of `g` with
multiplicity, the analogues of those of the zero charge (`ContinuousMap.zeroCharge`), which counts
the zeros of `g` along a disc:

* **naturality**: pulling back along a map of pairs `(B', B' ∖ Z') ⟶ (B, B ∖ Z)` gives the zero
  class of the composite (`ContinuousMap.singularCohomologyMap_zeroClass`);
* **vacuum**: it vanishes when `g` vanishes nowhere
  (`ContinuousMap.zeroClass_eq_zero_of_forall_ne_zero`);
* **homotopy invariance**: a homotopy from `g₀` to `g₁` through functions nonzero off `Z` does not
  change it (`ContinuousMap.zeroClass_eq_of_homotopy`). With excision, this gives Rouché's
  principle for a closed `Z`: if `‖g₀ - g₁‖ < ‖g₁‖` on `U ∖ Z` for an open neighbourhood `U` of
  `Z`, then `g₀` and `g₁` have the same zero class
  (`ContinuousMap.zeroClass_eq_of_forall_mem_norm_sub_lt`), since the straight-line homotopy
  between them on `U` does not vanish off `Z`;
* **gauge invariance**: multiplying `g` by a function `u` vanishing nowhere does not change it
  (`ContinuousMap.zeroClass_mul_left`), with no hypothesis on `B`, although `u` need not have a
  logarithm;
* **multiplicity**: the zero class of `g ^ m` is `m` times that of `g`
  (`ContinuousMap.zeroClass_pow`), and so is the zero class of `u * g ^ m` for `u` vanishing nowhere
  (`ContinuousMap.zeroClass_mul_pow`);
* **degree**: on an oriented surface, the zero class of a function with compact zero set pairs with
  the fundamental class along the zero set to the local degree of the function at the origin
  (`ContinuousMap.kronecker_zeroClass_fundamentalClassOn`); for a function vanishing at a single
  point, it pairs with the local orientation there to the local index of the function at that point
  (`ContinuousMap.kronecker_zeroClass_eq_localIndex`).

The multiplicity law is the local model for the line bundle of a divisor with multiplicities. A
section `α` of a complex line which, in a local trivialization, is `u * g ^ m` with `u` vanishing
nowhere, vanishes to order `m` along the zero set of `g`, and its relative Euler class there is `m`
times the zero class of the defining function `g`. Summing over components through the locality
of relative Euler classes
(`TauCeti.VectorBundleOrientation.singularCohomologyMap_interPairMapOfSubset_thomClass`) is how the
first Chern class of a line is compared with the weighted zero divisor of a section, as for the
line `E ≃ O(Σ mₐ Cₐ)` of a limit of Seiberg–Witten solutions in Taubes's analysis.

The multiplicity law is the action of the power map `z ↦ z ^ m` on `H²(ℂ, ℂ ∖ {0}; ℤ)`, which is
multiplication by its local index `m` at the origin
(`TauCeti.singularCohomologyMap_pow_localCohomologyClass`, from
`Orientation.singularCohomologyMap_localCohomologyClass_eq_localIndex_smul` and
`TauCeti.HomologicalOrientation.localIndex_pow`). The zero class of the identity of `ℂ` is the
generator itself (`ContinuousMap.zeroClass_id`). Gauge invariance factors `u * g` through the pair
`(ℂ* × ℂ, ℂ* × ℂ*)`, the Thom pair of the product bundle `ℂ* × ℂ → ℂ*` (`TauCeti.prodThomPair`),
on which multiplication `(w, z) ↦ w z` and the projection `(w, z) ↦ z` pull back the generator to
the same class: classes of that pair in degree two are determined on the fibres
(`TauCeti.singularCohomology_prodThomPair_ext`), and on the fibre over `w` multiplication by
`w ≠ 0` has local index one.

## Main definitions

* `ContinuousMap.zeroClass`: the zero class `g^* γ ∈ H²(B, B ∖ Z; ℤ)` of `g : B → ℂ`.

## Main results

* `ContinuousMap.zeroClass_id`: the zero class of the identity of `ℂ` is the generator.
* `ContinuousMap.singularCohomologyMap_zeroClass`: naturality.
* `ContinuousMap.zeroClass_eq_zero_of_forall_ne_zero`: the vacuum law.
* `ContinuousMap.zeroClass_eq_of_homotopy`, `ContinuousMap.zeroClass_eq_of_forall_mem_norm_sub_lt`:
  homotopy invariance and Rouché's principle.
* `ContinuousMap.zeroClass_mul_left`: invariance under nowhere vanishing factors.
* `ContinuousMap.zeroClass_pow`, `ContinuousMap.zeroClass_mul_pow`: the multiplicity law.
* `ContinuousMap.kronecker_zeroClass_fundamentalClassOn`: the pairing with the fundamental class
  along the zero set is the local degree.
* `ContinuousMap.kronecker_zeroClass_eq_localIndex`: for a function vanishing at a single point, the
  pairing with the local orientation there is the local index.
* `TauCeti.singularCohomologyMap_pow_localCohomologyClass`: the power map `z ↦ z ^ m` acts on
  `H²(ℂ, ℂ ∖ {0}; ℤ)` by multiplication by `m`.

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer (1982), §6 and §12 (Thom classes, Euler classes of sections and Poincaré duals of zero
  sets).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Module Set TauCeti

namespace ContinuousMap

variable {B : Type} [TopologicalSpace B]

/-- A function nonzero off `Z` maps the complement of `Z` into `ℂ ∖ {0}`. -/
theorem mapsTo_compl_compl_zero (g : C(B, ℂ)) {Z : Set B} (hZ : ∀ b ∉ Z, g b ≠ 0) :
    MapsTo g Zᶜ ({0}ᶜ : Set ℂ) :=
  fun b hb ↦ hZ b hb

/-- **The zero class of a complex function.** For a continuous `g : B → ℂ` nonzero off `Z`, the
pull-back along the map of pairs `g : (B, B ∖ Z) ⟶ (ℂ, ℂ ∖ {0})` of the generator of
`H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation of `ℂ`: the relative Euler class of `g`,
read as a section of the trivial complex line, in `H²(B, B ∖ Z; ℤ)`. -/
def zeroClass (g : C(B, ℂ)) {Z : Set B} (hZ : ∀ b ∉ Z, g b ≠ 0) :
    (TopPair.ofSubset (Zᶜ : Set (TopCat.of B))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  TopPair.singularCohomologyMap
    (TopPair.ofSubsetMap (TopCat.ofHom g) (g.mapsTo_compl_compl_zero hZ)) 2
    (Complex.orientation.localCohomologyClass Complex.finrank_real_complex)

theorem zeroClass_def (g : C(B, ℂ)) {Z : Set B} (hZ : ∀ b ∉ Z, g b ≠ 0) :
    g.zeroClass hZ = TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (TopCat.ofHom g) (g.mapsTo_compl_compl_zero hZ)) 2
      (Complex.orientation.localCohomologyClass Complex.finrank_real_complex) :=
  (rfl)

/-- The zero class of the identity of `ℂ`, nonzero off the origin, is the generator of
`H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation. -/
@[simp]
theorem zeroClass_id :
    (ContinuousMap.id ℂ).zeroClass (Z := {0}) (fun _ hz ↦ by simpa using hz) =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex := by
  rw [zeroClass_def, show TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.id ℂ)) _ = 𝟙 _ from
    TopPair.ofSubsetMap_id _, TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply]

/-- **Naturality of the zero class.** Pulling the zero class of `g` back along a map of pairs
`h : (B', B' ∖ Z') ⟶ (B, B ∖ Z)` gives the zero class of `g ∘ h`. -/
theorem singularCohomologyMap_zeroClass {B' : Type} [TopologicalSpace B'] (h : C(B', B))
    {Z : Set B} {Z' : Set B'} (hh : MapsTo h Z'ᶜ Zᶜ) (g : C(B, ℂ)) (hZ : ∀ b ∉ Z, g b ≠ 0)
    (hZ' : ∀ b ∉ Z', g.comp h b ≠ 0) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of B') (Y := TopCat.of B) (TopCat.ofHom h) hh) 2
        (g.zeroClass hZ) =
      (g.comp h).zeroClass hZ' := by
  rw [zeroClass_def, zeroClass_def, ← TopPair.singularCohomologyMap_comp_apply,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g'' := TopCat.ofHom (g.comp h)) _ _
      ((g.comp h).mapsTo_compl_compl_zero hZ') (by ext; rfl)]

/-- **The vacuum law.** The zero class of a function vanishing nowhere is zero. -/
theorem zeroClass_eq_zero_of_forall_ne_zero (g : C(B, ℂ)) {Z : Set B} (hZ : ∀ b ∉ Z, g b ≠ 0)
    (hg : ∀ b, g b ≠ 0) : g.zeroClass hZ = 0 := by
  -- The map of pairs factors through the pair `(ℂ ∖ {0}, ℂ ∖ {0})`, which has no relative
  -- cohomology.
  let g' : C(B, {z : ℂ // z ≠ 0}) := ⟨fun b ↦ ⟨g b, hg b⟩, by fun_prop⟩
  let i : C({z : ℂ // z ≠ 0}, ℂ) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hg' : MapsTo g' Zᶜ (univ : Set {z : ℂ // z ≠ 0}) := mapsTo_univ _ _
  have hi : MapsTo i univ ({0}ᶜ : Set ℂ) := fun z _ ↦ z.property
  have hP : IsZero ((TopPair.ofSubset (univ : Set (TopCat.of {z : ℂ // z ≠ 0}))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :=
    TopPair.isZero_singularCohomology_of_surjective_map _ _ _ _
      (fun z ↦ ⟨(⟨z, mem_univ z⟩ : (univ : Set (TopCat.of {z : ℂ // z ≠ 0}))), rfl⟩) 2
  have := ModuleCat.isZero_iff_subsingleton.1 hP
  rw [zeroClass_def, ← TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (X := TopCat.of B)
    (Y := TopCat.of {z : ℂ // z ≠ 0}) (g := TopCat.ofHom g') (g' := TopCat.ofHom i) hg' hi _
    (by ext; rfl), TopPair.singularCohomologyMap_comp_apply, Subsingleton.elim
    (TopPair.singularCohomologyMap _ 2 (Complex.orientation.localCohomologyClass _)) 0, map_zero]

/-- **Homotopy invariance of the zero class.** A homotopy from `g₀` to `g₁` through functions
that are nonzero off `Z` at every time does not change the zero class. -/
theorem zeroClass_eq_of_homotopy {g₀ g₁ : C(B, ℂ)} {Z : Set B} (hZ₀ : ∀ b ∉ Z, g₀ b ≠ 0)
    (hZ₁ : ∀ b ∉ Z, g₁ b ≠ 0) (F : g₀.Homotopy g₁) (hF : ∀ t, ∀ b ∉ Z, F (t, b) ≠ 0) :
    g₀.zeroClass hZ₀ = g₁.zeroClass hZ₁ := by
  rw [zeroClass_def, zeroClass_def]
  exact ConcreteCategory.congr_hom ((TopPair.ofSubsetHomotopy (X := TopCat.of B)
    (Y := TopCat.of ℂ) (g₀ := TopCat.ofHom g₀) (g₁ := TopCat.ofHom g₁) F
    fun t b hb ↦ hF t b hb).congr_singularCohomologyMap _ _ _ 2) _

/-- **Rouché's principle for the zero class.** Let `Z` be closed, with an open neighbourhood `U`.
If `‖g₀ b - g₁ b‖ < ‖g₁ b‖` at every point `b` of `U ∖ Z`, then `g₀` and `g₁` have the same zero
class. The estimate is only needed on `U`. -/
theorem zeroClass_eq_of_forall_mem_norm_sub_lt {g₀ g₁ : C(B, ℂ)} {Z U : Set B}
    (hZ₀ : ∀ b ∉ Z, g₀ b ≠ 0) (hZ₁ : ∀ b ∉ Z, g₁ b ≠ 0) (hU : IsOpen U) (hZ : IsClosed Z)
    (hZU : Z ⊆ U) (h : ∀ b ∈ U, b ∉ Z → ‖g₀ b - g₁ b‖ < ‖g₁ b‖) :
    g₀.zeroClass hZ₀ = g₁.zeroClass hZ₁ := by
  rw [zeroClass_def, zeroClass_def]
  exact ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_ofSubsetMap_eq_of_homotopy
    (X := TopCat.of B) (Y := TopCat.of ℂ) (g₀ := TopCat.ofHom g₀) (g₁ := TopCat.ofHom g₁) hU hZ hZU
    _ _ (.affine (g₀.comp ⟨Subtype.val, continuous_subtypeVal⟩)
      (g₁.comp ⟨Subtype.val, continuous_subtypeVal⟩))
    (fun t b hb ↦ Homotopy.affine_apply_ne_zero_of_norm_sub_lt (h b b.property hb)) 2) _

/-- **The zero class counts the zeros with their local degree.** Let `M` be a surface with
homological orientation `o`, and let `g : M → ℂ` be continuous with compact zero set. The zero
class of `g` pairs with the fundamental class `[M]_{g⁻¹(0)}` of `M` along the zero set to the local
degree of `g` at the origin, for any homological orientation `oℂ` of `ℂ` selecting the complex
orientation at the origin. -/
theorem kronecker_zeroClass_fundamentalClassOn {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    (o : HomologicalOrientation M E 2) (hE : finrank ℝ E = 2) (oℂ : HomologicalOrientation ℂ ℂ 2)
    (hoℂ : oℂ 0 = Complex.orientation.localOrientation Complex.finrank_real_complex) (g : C(M, ℂ))
    (h : IsCompact (g ⁻¹' {0})) :
    (((TopPair.ofSubset ((g ⁻¹' {0})ᶜ : Set (TopCat.of M))).singularKronecker ℤ 2
      (g.zeroClass fun _ hb ↦ hb)).hom (o.fundamentalClassOn hE h)).down =
      o.localDegree oℂ hE g 0 :=
  Complex.orientation.kronecker_singularCohomologyMap_localCohomologyClass_fundamentalClassOn
    Complex.finrank_real_complex o hE oℂ hoℂ g h

/-- **The zero class at an isolated zero is the local index.** Let `M` be a surface with
homological orientation `o`, and let `g : M → ℂ` be continuous, vanishing at `x` and nowhere else.
The zero class of `g` in `H²(M, M ∖ {x}; ℤ)` pairs with the local orientation `o x` to the local
index of `g` at `x`, for any homological orientation `oℂ` of `ℂ` selecting the complex orientation
at the origin. -/
theorem kronecker_zeroClass_eq_localIndex {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    (o : HomologicalOrientation M E 2) (hE : finrank ℝ E = 2) (oℂ : HomologicalOrientation ℂ ℂ 2)
    (hoℂ : oℂ 0 = Complex.orientation.localOrientation Complex.finrank_real_complex) (g : C(M, ℂ))
    {x : M} (hg : g ⁻¹' {0} = {x}) :
    (((TopPair.ofSubset (({x} : Set M)ᶜ : Set (TopCat.of M))).singularKronecker ℤ 2
      (g.zeroClass fun b hb h0 ↦ hb (hg ▸ h0 : b ∈ ({x} : Set M)))).hom (o x).val).down =
      o.localIndex oℂ g x := by
  -- The zero set is `{x}`, along which the fundamental class is the local orientation at `x` and
  -- the local degree at the origin is the local index at `x`.
  have key : ∀ (Z : Set M) (hZ : g ⁻¹' {0} = Z) (hc : IsCompact Z),
      (((TopPair.ofSubset (Zᶜ : Set (TopCat.of M))).singularKronecker ℤ 2
        (g.zeroClass fun b hb h0 ↦ hb (hZ ▸ h0 : b ∈ Z))).hom (o.fundamentalClassOn hE hc)).down =
        o.localDegree oℂ hE g 0 := by
    rintro Z rfl hc
    exact kronecker_zeroClass_fundamentalClassOn o hE oℂ hoℂ g hc
  rw [← o.localDegree_eq_localIndex oℂ hE Complex.finrank_real_complex g hg,
    ← key {x} hg isCompact_singleton, HomologicalOrientation.fundamentalClassOn_singleton]

end ContinuousMap

namespace TauCeti

/-- A map `f : ℂ → ℂ` vanishing at the origin and nowhere else, whose local index at the origin
is `c` for every homological orientation of `ℂ`, pulls the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)`
selected by the complex orientation back to `c` times that generator. -/
private theorem singularCohomologyMap_localCohomologyClass_of_localIndex (f : C(ℂ, ℂ))
    (hf₀ : f 0 = 0) (hf : f ⁻¹' {0} ⊆ {0}) {c : ℤ}
    (hc : ∀ o : HomologicalOrientation ℂ ℂ 2, o.localIndex o f 0 = c) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of ℂ) (Y := TopCat.of ℂ) (B := {0}ᶜ) (B' := {0}ᶜ)
          (TopCat.ofHom f) ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 hf))) 2
        (Complex.orientation.localCohomologyClass Complex.finrank_real_complex) =
      c • Complex.orientation.localCohomologyClass Complex.finrank_real_complex := by
  have h := Complex.orientation.singularCohomologyMap_localCohomologyClass_eq_localIndex_smul
    Complex.finrank_real_complex (.ofSimplyConnectedSpace 0
      (Complex.orientation.localOrientation Complex.finrank_real_complex))
    (HomologicalOrientation.ofSimplyConnectedSpace_apply_self _ _) f hf₀ hf
  rwa [hc] at h

/-- **The power map acts on `H²(ℂ, ℂ ∖ {0}; ℤ)` by `m`.** The power map `z ↦ z ^ m` of the pair
`(ℂ, ℂ ∖ {0})` pulls the generator selected by the complex orientation back to `m` times that
generator: for `m ≠ 0` it acts by its local index `m` at the origin. -/
theorem singularCohomologyMap_pow_localCohomologyClass (m : ℕ) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (TopCat.ofHom ⟨(· ^ m), continuous_pow m⟩)
          (fun _ hz ↦ pow_ne_zero m hz)) 2
        (Complex.orientation.localCohomologyClass Complex.finrank_real_complex) =
      (m : ℤ) • Complex.orientation.localCohomologyClass Complex.finrank_real_complex := by
  rcases eq_or_ne m 0 with rfl | hm
  · -- The map `z ↦ z ^ 0` vanishes nowhere.
    rw [Nat.cast_zero, zero_smul]
    exact ContinuousMap.zeroClass_eq_zero_of_forall_ne_zero ⟨(· ^ 0), continuous_pow 0⟩
      (Z := {0}) (fun _ hz ↦ pow_ne_zero 0 hz) fun _ ↦ by simp
  exact singularCohomologyMap_localCohomologyClass_of_localIndex ⟨(· ^ m), continuous_pow m⟩
    (zero_pow hm) (fun _ hz ↦ (pow_eq_zero_iff hm).1 hz) fun o ↦ o.localIndex_pow m

/-- Multiplication `(w, z) ↦ w z` on `ℂ* × ℂ`. -/
private def mulMap : C({z : ℂ // z ≠ 0} × ℂ, ℂ) := ⟨fun p ↦ p.1.val * p.2, by fun_prop⟩

/-- Multiplication maps `ℂ* × ℂ*` into `ℂ ∖ {0}`. -/
private theorem mapsTo_mulMap : MapsTo mulMap {p | p.2 ≠ 0} ({0}ᶜ : Set ℂ) :=
  fun p hp ↦ mul_ne_zero p.1.property hp

/-- On the fibre of `ℂ* × ℂ → ℂ*` over `w`, multiplication `(w, z) ↦ w z` is multiplication by
`w ≠ 0`, which fixes the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)`. So multiplication and the projection
`(w, z) ↦ z` pull the generator back to the same class of the Thom pair `(ℂ* × ℂ, ℂ* × ℂ*)`. -/
private theorem singularCohomologyMap_mulMap_localCohomologyClass :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of ({z : ℂ // z ≠ 0} × ℂ)) (Y := TopCat.of ℂ)
          (TopCat.ofHom mulMap) mapsTo_mulMap) 2
        (Complex.orientation.localCohomologyClass Complex.finrank_real_complex) =
      TopPair.singularCohomologyMap (prodThomPairSnd {z : ℂ // z ≠ 0} ℂ) 2
        (Complex.orientation.localCohomologyClass Complex.finrank_real_complex) := by
  -- Classes of the Thom pair in the top degree are determined on the fibres; the degree
  -- `finrank ℝ ℂ` of that statement is `2` only propositionally.
  have key {d : ℕ} (hd : finrank ℝ ℂ = d)
      {x y : (prodThomPair {z : ℂ // z ≠ 0} ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ))
        ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) d}
      (h : ∀ w, TopPair.singularCohomologyMap (prodThomPairFiberMap ℂ w) d x =
        TopPair.singularCohomologyMap (prodThomPairFiberMap ℂ w) d y) : x = y := by
    subst hd
    exact singularCohomology_prodThomPair_ext h
  refine key Complex.finrank_real_complex fun w ↦ ?_
  let μ : C(ℂ, ℂ) := ⟨(w.val * ·), continuous_const.mul continuous_id⟩
  have hμ : μ ⁻¹' {0} ⊆ {0} := fun z hz ↦ (mul_eq_zero.1 hz).resolve_left w.property
  have h := singularCohomologyMap_localCohomologyClass_of_localIndex μ (mul_zero _) hμ fun o ↦
    o.localIndex_eq_one_of_hasDerivAt ((hasDerivAt_id (0 : ℂ)).const_mul w.val)
      (by simpa using w.property)
  rw [one_smul] at h
  -- On the fibre over `w`, multiplication is the map of pairs of `μ`.
  have hfib : prodThomPairFiberMap ℂ w ≫
      TopPair.ofSubsetMap (X := TopCat.of ({z : ℂ // z ≠ 0} × ℂ)) (Y := TopCat.of ℂ)
        (TopCat.ofHom mulMap) mapsTo_mulMap =
      TopPair.ofSubsetMap (TopCat.ofHom μ) ((mapsTo_preimage _ _).mono_left
        (compl_subset_compl.2 hμ)) :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
      simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, TopPair.ofSubsetMap_fst_apply]
      exact congrArg mulMap (prodThomPairFiberMap_fst_apply ℂ w x))
  rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply,
    prodThomPairFiberMap_comp_prodThomPairSnd, TopPair.singularCohomologyMap_id, hfib, h,
    ConcreteCategory.id_apply]

end TauCeti

namespace ContinuousMap

variable {B : Type} [TopologicalSpace B]

/-- **Gauge invariance of the zero class.** Multiplying `g` by a function `u` vanishing nowhere does
not change its zero class. No hypothesis on `B` is needed: `u` need not have a logarithm. -/
theorem zeroClass_mul_left (u g : C(B, ℂ)) (hu : ∀ b, u b ≠ 0) {Z : Set B}
    (hZ : ∀ b ∉ Z, g b ≠ 0) :
    (u * g).zeroClass (fun b hb ↦ mul_ne_zero (hu b) (hZ b hb)) = g.zeroClass hZ := by
  -- Factor both maps of pairs through `b ↦ (u b, g b) : (B, B ∖ Z) ⟶ (ℂ* × ℂ, ℂ* × ℂ*)`.
  let ug : C(B, {z : ℂ // z ≠ 0} × ℂ) := ⟨fun b ↦ (⟨u b, hu b⟩, g b), by fun_prop⟩
  have hug : MapsTo ug Zᶜ {p | p.2 ≠ 0} := fun b hb ↦ hZ b hb
  let ψ : TopPair.ofSubset (Zᶜ : Set (TopCat.of B)) ⟶ prodThomPair {z : ℂ // z ≠ 0} ℂ :=
    TopPair.ofSubsetMap (TopCat.ofHom ug) hug
  have hmul : TopPair.ofSubsetMap (TopCat.ofHom (u * g))
      ((u * g).mapsTo_compl_compl_zero fun b hb ↦ mul_ne_zero (hu b) (hZ b hb)) =
      ψ ≫ TopPair.ofSubsetMap (X := TopCat.of ({z : ℂ // z ≠ 0} × ℂ)) (Y := TopCat.of ℂ)
        (TopCat.ofHom mulMap) mapsTo_mulMap :=
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by ext; rfl)).symm
  have hsnd : TopPair.ofSubsetMap (TopCat.ofHom g) (g.mapsTo_compl_compl_zero hZ) =
      ψ ≫ prodThomPairSnd {z : ℂ // z ≠ 0} ℂ :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
      simp only [ψ, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
        TopPair.ofSubsetMap_fst_apply]
      exact (prodThomPairSnd_fst_apply ℂ (ug x)).symm)
  rw [zeroClass_def, zeroClass_def, hmul, hsnd, TopPair.singularCohomologyMap_comp_apply,
    TopPair.singularCohomologyMap_comp_apply, singularCohomologyMap_mulMap_localCohomologyClass]

/-- **The multiplicity law of the zero class.** The zero class of `g ^ m` is `m` times the zero
class of `g`. -/
theorem zeroClass_pow (g : C(B, ℂ)) {Z : Set B} (hZ : ∀ b ∉ Z, g b ≠ 0) (m : ℕ) :
    (g ^ m).zeroClass (fun b hb ↦ by simpa using pow_ne_zero m (hZ b hb)) =
      m • g.zeroClass hZ := by
  -- The map of pairs of `g ^ m` is that of `g` followed by the power map of `ℂ`.
  rw [zeroClass_def, zeroClass_def, ← TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq
    (g := TopCat.ofHom g) (g' := TopCat.ofHom ⟨(· ^ m), continuous_pow m⟩)
    (g.mapsTo_compl_compl_zero hZ) (fun _ hz ↦ pow_ne_zero m hz) _ (by ext; simp),
    TopPair.singularCohomologyMap_comp_apply, singularCohomologyMap_pow_localCohomologyClass m,
    map_zsmul, natCast_zsmul]

/-- **The zero class of a section vanishing to order `m`.** If `u` vanishes nowhere, the zero class
of `u * g ^ m` is `m` times the zero class of `g`: a function which is, up to a unit, the `m`-th
power of a defining function of its zero set has `m` times the zero class of that defining
function. -/
theorem zeroClass_mul_pow (u g : C(B, ℂ)) (hu : ∀ b, u b ≠ 0) {Z : Set B}
    (hZ : ∀ b ∉ Z, g b ≠ 0) (m : ℕ) :
    (u * g ^ m).zeroClass
        (fun b hb ↦ by simpa using mul_ne_zero (hu b) (pow_ne_zero m (hZ b hb))) =
      m • g.zeroClass hZ := by
  rw [zeroClass_mul_left u (g ^ m) hu fun b hb ↦ by simpa using pow_ne_zero m (hZ b hb),
    zeroClass_pow g hZ m]

end ContinuousMap
