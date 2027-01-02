/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.Devissage
public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.TorPairing

/-!
# Derived intersections on a regular formal scheme

Let `X` be a regular formal scheme of finite dimension whose structure sheaf is coherent, for
instance a regular noetherian formal scheme of finite dimension, and let `i : Y ⟶ X` and
`j : Z ⟶ X` be closed immersions of noetherian formal schemes. By dévissage, `K′₀(Y)` is the
Grothendieck group of the coherent `𝒪_X`-modules formally supported on `Y`
(`TauCeti.FormalScheme.cohK0EquivCohSupported`), so the Tor pairing
(`TauCeti.FormalScheme.IdealSheafData.torPairing`) becomes a biadditive map

`K′₀(Y) × K′₀(Z) → K′₀(Y ∩ Z)`, `[F] · [G] = ∑ n, (-1)ⁿ [Tor_n(i_* F, j_* G)]`.

Here `Tor_n(i_* F, j_* G)` is killed by the ideal sheaves of `Y` and of `Z`, so it is the direct
image of a coherent module on `Y ∩ Z`, namely of its restriction. The value `[𝒪_Y] · [𝒪_Z]` is the
class of the **derived intersection** of `Y` and `Z` in `X`.

We take the values of the pairing in `K′₀(W)` for any closed immersion `k : W ⟶ X` such that `W`
contains `Y ∩ Z`, that is, `ker k ≤ ker i ⊔ ker j`. For `W = Y ∩ Z`, given by an equality, this is
the pairing above.

## Main definitions

* `TauCeti.FormalScheme.cohK0TorPairing`: the pairing `K′₀(Y) →+ K′₀(Z) →+ K′₀(W)`.
* `TauCeti.FormalScheme.derivedIntersectionClass`: the class of the derived intersection of `Y` and
  `Z` in `K′₀(W)`.

## Main results

* `TauCeti.FormalScheme.cohK0TorPairing_of_of`: the values of the pairing on classes of modules.
* `TauCeti.FormalScheme.cohK0TorPairing_comm`, `TauCeti.FormalScheme.cohK0TorPairing_assoc`,
  `TauCeti.FormalScheme.cohK0TorPairing_tensorUnit_left`,
  `TauCeti.FormalScheme.cohK0TorPairing_tensorUnit_right`: symmetry, associativity and the unit
  `[𝒪_X]`.
* `TauCeti.FormalScheme.cohK0Pushforward_cohK0TorPairing`,
  `TauCeti.FormalScheme.cohK0TorPairing_cohK0Pushforward_left`,
  `TauCeti.FormalScheme.cohK0TorPairing_cohK0Pushforward_right`: compatibility with direct images
  along closed immersions.
* `TauCeti.FormalScheme.cohK0TorPairing_of_cokernel_eq_zero`: the class of the structure sheaf of a
  principal divisor `V(a)` kills `K′₀(Z)` in `K′₀(W)` for `Z ⊆ W`.
* `TauCeti.FormalScheme.cohK0EquivCohSupported_symm_homologyClass_strictK0Cup`: the homology class
  map `K₀^Y(X) → K′₀(Y)` carries the cup product to the pairing.
* `TauCeti.FormalScheme.derivedIntersectionClass_eq_sum`: the class of the derived intersection is
  `∑ n, (-1)ⁿ [Tor_n(i_* 𝒪_Y, j_* 𝒪_Z)]`.
* `TauCeti.FormalScheme.cohK0EquivCohSupported_derivedIntersectionClass`,
  `TauCeti.FormalScheme.cohK0Pushforward_derivedIntersectionClass`: the class of the derived
  intersection in `K₀(Coh_W(X))`, and its direct images.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.1.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe w w₁ w₂ w₃ w₄ w₅ w₆ u

namespace TauCeti.FormalScheme

open IdealSheafData

section Coherent

variable {X Y Y' Z Z' W W' : FormalScheme.{u}} [X.sheaf.IsCoherentRing]
  [HasDerivedCategory.{w} X.Modules] [X.IsRegular]
  [Y.IsLocallyNoetherian] [CompactSpace Y] [Z.IsLocallyNoetherian] [CompactSpace Z]
  [W.IsLocallyNoetherian] [CompactSpace W] [EssentiallySmall.{w₃} W.Coh]
  (hX : X.dim < ⊤) (i : Y ⟶ X) (j : Z ⟶ X) (k : W ⟶ X) [IsClosedImmersion i]
  [IsClosedImmersion j] [IsClosedImmersion k]

/-! ### The pairing -/

section Pairing

variable [EssentiallySmall.{w₁} Y.Coh] [EssentiallySmall.{w₂} Z.Coh]

/-- **The Tor pairing** `K′₀(Y) × K′₀(Z) → K′₀(W)`, `[F] · [G] = ∑ n, (-1)ⁿ [Tor_n(i_* F, j_* G)]`,
for closed immersions `i`, `j` and `k` of `Y`, `Z` and `W` into a regular formal scheme `X` of
finite dimension, such that `W` contains `Y ∩ Z`. -/
noncomputable def cohK0TorPairing (h : ker k ≤ ker i ⊔ ker j) : CohK0 Y →+ CohK0 Z →+ CohK0 W :=
  (((torPairing.{w, u + 1, u + 1, u + 1} hX h).compl₂
    (cohK0EquivCohSupported j rfl).toAddMonoidHom).compr₂
      (cohK0EquivCohSupported k rfl).symm.toAddMonoidHom).comp
        (cohK0EquivCohSupported i rfl).toAddMonoidHom

/-- Under the dévissage isomorphisms, the pairing on `K′₀` is the Tor pairing on the Grothendieck
groups of the coherent `𝒪_X`-modules with supports. -/
@[simp]
theorem cohK0EquivCohSupported_cohK0TorPairing (h : ker k ≤ ker i ⊔ ker j) (x : CohK0 Y)
    (y : CohK0 Z) :
    (cohK0EquivCohSupported k rfl (cohK0TorPairing hX i j k h x y : CohK0 W) :
        AbelianK0.{u + 1} (ker k).cohSupported.FullSubcategory) =
      torPairing.{w, u + 1, u + 1, u + 1} hX h (cohK0EquivCohSupported i rfl x)
        (cohK0EquivCohSupported j rfl y) := by
  simp only [cohK0TorPairing, AddMonoidHom.comp_apply, AddMonoidHom.compr₂_apply,
    AddMonoidHom.compl₂_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]

/-- `[F] · [G] = ∑ n ∈ s, (-1)ⁿ [Tor_n(i_* F, j_* G)]`, for any finite set `s` of degrees outside
which `Tor_n(i_* F, j_* G)` vanishes. These sheaves are read on `W` by restriction. -/
theorem cohK0TorPairing_of_of (h : ker k ≤ ker i ⊔ ker j) (F : Y.Coh) (G : Z.Coh) {s : Finset ℕ}
    (hs : ∀ n ∉ s, IsZero (((derivedTor X.Modules n).obj ((Modules.pushforward i).obj F.obj)).obj
      ((Modules.pushforward j).obj G.obj))) :
    cohK0TorPairing hX i j k h (.of F) (.of G) = ∑ n ∈ s, (-1 : ℤ) ^ n •
      (.of ((Coh.pullback k).obj (((Coh.tor X n).obj ((Coh.pushforward i).obj F)).obj
        ((Coh.pushforward j).obj G))) : CohK0 W) := by
  refine (cohK0EquivCohSupported.{w₃, u + 1} k rfl).injective ?_
  rw [cohK0EquivCohSupported_cohK0TorPairing, cohK0EquivCohSupported_of, cohK0EquivCohSupported_of,
    map_sum]
  refine (torPairing_of_of hX h ⟨(Modules.pushforward i).obj F.obj, _⟩
    ⟨(Modules.pushforward j).obj G.obj, _⟩ hs).trans (Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [map_zsmul]
  -- `ker k` kills `Tor_n(i_* F, j_* G)`, so its class is that of its restriction to `W`
  have hk := h.trans (sup_le
    ((ker_le_annihilator_pushforward i F.obj).trans
      (SheafOfModules.annihilator_le_annihilator_derivedTor_left (R := X.sheaf) _ _ n))
    ((ker_le_annihilator_pushforward j G.obj).trans
      (SheafOfModules.annihilator_le_annihilator_derivedTor_right (R := X.sheaf) _ _ n)))
  refine congrArg _ (((AddEquiv.symm_apply_eq _).1
    (cohK0EquivCohSupported_symm_of_of_ker_le_annihilator k rfl _ hk)).trans
      (congrArg (fun T : X.Coh ↦ cohK0EquivCohSupported k rfl
        (.of ((Coh.pullback k).obj T) : CohK0 W)) (ObjectProperty.FullSubcategory.ext ?_)))
  rw [Coh.tor_obj_obj_obj, Coh.pushforward_obj_obj, Coh.pushforward_obj_obj]

/-- The pairing on `K′₀` is symmetric. -/
theorem cohK0TorPairing_comm (h : ker k ≤ ker i ⊔ ker j) (x : CohK0 Y) (y : CohK0 Z) :
    (cohK0TorPairing hX i j k h x y : CohK0 W) =
      cohK0TorPairing hX j i k (h.trans_eq (sup_comm _ _)) y x := by
  refine (cohK0EquivCohSupported.{w₃, u + 1} k rfl).injective ?_
  rw [cohK0EquivCohSupported_cohK0TorPairing, cohK0EquivCohSupported_cohK0TorPairing,
    torPairing_comm]

/-- The pairing with values in a larger closed formal subscheme `W'` is the direct image of the one
with values in `W`. -/
@[simp]
theorem cohK0Pushforward_cohK0TorPairing [W'.IsLocallyNoetherian] [CompactSpace W']
    [EssentiallySmall.{w₄} W'.Coh] (m : W ⟶ W') (k' : W' ⟶ X) [IsClosedImmersion m]
    [IsClosedImmersion k'] (h : ker (m ≫ k') ≤ ker i ⊔ ker j) (x : CohK0 Y) (y : CohK0 Z) :
    cohK0Pushforward m (cohK0TorPairing hX i j (m ≫ k') h x y : CohK0 W) =
      (cohK0TorPairing hX i j k' ((ker_le_ker_comp m k').trans h) x y : CohK0 W') := by
  refine (cohK0EquivCohSupported.{w₄, u + 1} k' rfl).injective ?_
  rw [← map_ιOfLE_cohK0EquivCohSupported m k' rfl rfl (cohSupported_anti (ker_le_ker_comp m k')),
    cohK0EquivCohSupported_cohK0TorPairing, cohK0EquivCohSupported_cohK0TorPairing,
    map_ιOfLE_torPairing _ _ (ker_le_ker_comp m k')]

/-- For `Y ⊆ Y'`, the direct image in `K′₀(Y')` of a class of `K′₀(Y)` has the same pairing with the
classes of `K′₀(Z)`. -/
@[simp]
theorem cohK0TorPairing_cohK0Pushforward_left [Y'.IsLocallyNoetherian] [CompactSpace Y']
    [EssentiallySmall.{w₄} Y'.Coh] (m : Y ⟶ Y') (i' : Y' ⟶ X) [IsClosedImmersion m]
    [IsClosedImmersion i'] (h : ker k ≤ ker i' ⊔ ker j) (x : CohK0 Y) (y : CohK0 Z) :
    (cohK0TorPairing hX i' j k h (cohK0Pushforward m x : CohK0 Y') y : CohK0 W) =
      cohK0TorPairing hX (m ≫ i') j k
        (h.trans (sup_le_sup_right (ker_le_ker_comp m i') _)) x y := by
  refine (cohK0EquivCohSupported.{w₃, u + 1} k rfl).injective ?_
  rw [cohK0EquivCohSupported_cohK0TorPairing, cohK0EquivCohSupported_cohK0TorPairing,
    ← map_ιOfLE_cohK0EquivCohSupported m i' rfl rfl (cohSupported_anti (ker_le_ker_comp m i')),
    torPairing_map_ιOfLE_left _ _ (ker_le_ker_comp m i')]

/-- For `Z ⊆ Z'`, the direct image in `K′₀(Z')` of a class of `K′₀(Z)` has the same pairing with the
classes of `K′₀(Y)`. -/
@[simp]
theorem cohK0TorPairing_cohK0Pushforward_right [Z'.IsLocallyNoetherian] [CompactSpace Z']
    [EssentiallySmall.{w₄} Z'.Coh] (m : Z ⟶ Z') (j' : Z' ⟶ X) [IsClosedImmersion m]
    [IsClosedImmersion j'] (h : ker k ≤ ker i ⊔ ker j') (x : CohK0 Y) (y : CohK0 Z) :
    (cohK0TorPairing hX i j' k h x (cohK0Pushforward m y : CohK0 Z') : CohK0 W) =
      cohK0TorPairing hX i (m ≫ j') k
        (h.trans (sup_le_sup_left (ker_le_ker_comp m j') _)) x y := by
  rw [cohK0TorPairing_comm, cohK0TorPairing_cohK0Pushforward_left, cohK0TorPairing_comm]

/-- The pairing on `K′₀` is associative, for any choice of the closed formal subschemes in which the
products are taken. -/
theorem cohK0TorPairing_assoc {U V : FormalScheme.{u}} [Y'.IsLocallyNoetherian] [CompactSpace Y']
    [EssentiallySmall.{w₄} Y'.Coh] [U.IsLocallyNoetherian] [CompactSpace U]
    [EssentiallySmall.{w₅} U.Coh] [V.IsLocallyNoetherian] [CompactSpace V]
    [EssentiallySmall.{w₆} V.Coh] (i' : Y' ⟶ X) (l : U ⟶ X) (m : V ⟶ X)
    [IsClosedImmersion i'] [IsClosedImmersion l] [IsClosedImmersion m]
    (h₁₂ : ker l ≤ ker i ⊔ ker j) (h₁₂₃ : ker k ≤ ker l ⊔ ker i')
    (h₂₃ : ker m ≤ ker j ⊔ ker i') (h₁₂₃' : ker k ≤ ker i ⊔ ker m) (x : CohK0 Y) (y : CohK0 Z)
    (z : CohK0 Y') :
    (cohK0TorPairing hX l i' k h₁₂₃ (cohK0TorPairing hX i j l h₁₂ x y : CohK0 U) z : CohK0 W) =
      cohK0TorPairing hX i m k h₁₂₃' x (cohK0TorPairing hX j i' m h₂₃ y z : CohK0 V) := by
  refine (cohK0EquivCohSupported.{w₃, u + 1} k rfl).injective ?_
  simp only [cohK0EquivCohSupported_cohK0TorPairing]
  exact torPairing_assoc hX h₁₂ h₁₂₃ h₂₃ h₁₂₃' _ _ _

/-- Let `φ : E ⟶ E` be an injective endomorphism of a coherent `𝒪_X`-module whose cokernel is the
direct image of a coherent module `F` on `Y`. Then the pairing of `[F]` with the classes of `K′₀(Z)`
is zero in `K′₀(W)` whenever `Z ⊆ W`. For `φ` the multiplication by a function `a` on `𝒪_X` which is
not a zero divisor, this says that `[𝒪_{V(a)}] · y = 0` in `K′₀(Z)` for `y ∈ K′₀(Z)` and every
`Z ⊆ X`, in particular for `Z ⊆ V(a)`. -/
theorem cohK0TorPairing_of_cokernel_eq_zero (h : ker k ≤ ker j) {E : X.Modules}
    [E.IsFinitePresentation] (φ : E ⟶ E) [Mono φ] (F : Y.Coh)
    (e : (Modules.pushforward i).obj F.obj ≅ cokernel φ) (y : CohK0 Z) :
    (cohK0TorPairing hX i j k (h.trans le_sup_right) (.of F : CohK0 Y) y : CohK0 W) = 0 := by
  have hφ : (ker i).cohSupported (cokernel φ) :=
    (ker i).cohSupported.prop_of_iso e (cohSupported_pushforward i le_rfl F.obj)
  refine (cohK0EquivCohSupported.{w₃, u + 1} k rfl).injective ?_
  rw [cohK0EquivCohSupported_cohK0TorPairing, cohK0EquivCohSupported_of, map_zero,
    AbelianK0.of_congr ((ker i).cohSupported.isoMk (Y := ⟨cokernel φ, hφ⟩) e),
    torPairing_of_cokernel_eq_zero hX h φ hφ]

/-- **The homology class map carries the cup product to the Tor pairing**: for the maps
`h_Y : K₀^Y(X) → K′₀(Y)` given by the homology class and dévissage,
`h_W(a ∪ b) = h_Y(a) · h_Z(b)`. -/
theorem cohK0EquivCohSupported_symm_homologyClass_strictK0Cup
    [EssentiallySmall.{w₄} (ker i).strictComplexes.FullSubcategory]
    [EssentiallySmall.{w₅} (ker j).strictComplexes.FullSubcategory]
    [EssentiallySmall.{w₆} (ker k).strictComplexes.FullSubcategory]
    (h : ker k ≤ ker i ⊔ ker j) (x : StrictK0 (ker i)) (y : StrictK0 (ker j)) :
    (cohK0EquivCohSupported.{w₃, u + 1} k rfl).symm (homologyClass _ (strictK0Cup h x y)) =
      cohK0TorPairing hX i j k h
        ((cohK0EquivCohSupported.{w₁, u + 1} i rfl).symm (homologyClass _ x))
        ((cohK0EquivCohSupported.{w₂, u + 1} j rfl).symm (homologyClass _ y)) := by
  rw [AddEquiv.symm_apply_eq, cohK0EquivCohSupported_cohK0TorPairing, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply, homologyClass_strictK0Cup hX]

end Pairing

/-! ### Derived intersections -/

/-- **The class of the derived intersection** `[𝒪_Y] · [𝒪_Z]` in `K′₀(W)` of closed formal
subschemes `Y` and `Z` of a regular formal scheme `X` of finite dimension, where `W` contains
`Y ∩ Z`. -/
noncomputable def derivedIntersectionClass (h : ker k ≤ ker i ⊔ ker j) : CohK0 W :=
  cohK0TorPairing.{w, u + 1, u + 1} hX i j k h (.of (𝟙_ Y.Coh)) (.of (𝟙_ Z.Coh))

/-- The class of the derived intersection is `∑ n ∈ s, (-1)ⁿ [Tor_n(i_* 𝒪_Y, j_* 𝒪_Z)]`, for any
finite set `s` of degrees outside which these Tor sheaves vanish. -/
theorem derivedIntersectionClass_eq_sum (h : ker k ≤ ker i ⊔ ker j) {s : Finset ℕ}
    (hs : ∀ n ∉ s, IsZero (((derivedTor X.Modules n).obj
      ((Modules.pushforward i).obj (𝟙_ Y.Coh).obj)).obj
        ((Modules.pushforward j).obj (𝟙_ Z.Coh).obj))) :
    derivedIntersectionClass hX i j k h = ∑ n ∈ s, (-1 : ℤ) ^ n •
      (.of ((Coh.pullback k).obj (((Coh.tor X n).obj ((Coh.pushforward i).obj (𝟙_ Y.Coh))).obj
        ((Coh.pushforward j).obj (𝟙_ Z.Coh)))) : CohK0 W) := by
  rw [derivedIntersectionClass, cohK0TorPairing_of_of.{w, u + 1, u + 1} hX i j k h _ _ hs]

/-- The class of the derived intersection is the pairing of the classes of the structure sheaves. -/
@[simp]
theorem cohK0TorPairing_of_tensorUnit_of_tensorUnit [EssentiallySmall.{w₁} Y.Coh]
    [EssentiallySmall.{w₂} Z.Coh] (h : ker k ≤ ker i ⊔ ker j) :
    cohK0TorPairing hX i j k h (.of (𝟙_ Y.Coh) : CohK0 Y) (.of (𝟙_ Z.Coh) : CohK0 Z) =
      (derivedIntersectionClass hX i j k h : CohK0 W) := by
  obtain ⟨d, hd⟩ := dim_lt_top_iff.1 hX
  -- both sides are given by the same Tor sheaves, whatever universes contain `K′₀(Y)` and `K′₀(Z)`
  have hs (n : ℕ) (hn : n ∉ Finset.range (d + 1)) := isZero_derivedTor_of_dim_le hd
    ((Modules.pushforward i).obj (𝟙_ Y.Coh).obj) ((Modules.pushforward j).obj (𝟙_ Z.Coh).obj)
    (n := n) (by simpa using hn)
  rw [derivedIntersectionClass_eq_sum hX i j k h hs,
    cohK0TorPairing_of_of.{w, w₁, w₂} hX i j k h _ _ hs]

/-- The derived intersections of `Y` with `Z` and of `Z` with `Y` have the same class. -/
theorem derivedIntersectionClass_comm (h : ker k ≤ ker i ⊔ ker j) :
    (derivedIntersectionClass hX i j k h : CohK0 W) =
      derivedIntersectionClass hX j i k (h.trans_eq (sup_comm _ _)) := by
  rw [derivedIntersectionClass, cohK0TorPairing_comm, derivedIntersectionClass]

/-- Under the dévissage isomorphism, the class of the derived intersection is the Tor pairing of the
classes of `i_* 𝒪_Y` and `j_* 𝒪_Z`. -/
@[simp]
theorem cohK0EquivCohSupported_derivedIntersectionClass (h : ker k ≤ ker i ⊔ ker j) :
    (cohK0EquivCohSupported k rfl (derivedIntersectionClass hX i j k h : CohK0 W) :
        AbelianK0.{u + 1} (ker k).cohSupported.FullSubcategory) =
      torPairing.{w, u + 1, u + 1, u + 1} hX h
        (.of ⟨(Modules.pushforward i).obj (𝟙_ Y.Coh).obj,
          cohSupported_pushforward i le_rfl (𝟙_ Y.Coh).obj⟩)
        (.of ⟨(Modules.pushforward j).obj (𝟙_ Z.Coh).obj,
          cohSupported_pushforward j le_rfl (𝟙_ Z.Coh).obj⟩) := by
  rw [derivedIntersectionClass, cohK0EquivCohSupported_cohK0TorPairing, cohK0EquivCohSupported_of,
    cohK0EquivCohSupported_of]

/-- The class of the derived intersection in a larger closed formal subscheme `W'` is the direct
image of the one in `W`. -/
@[simp]
theorem cohK0Pushforward_derivedIntersectionClass [W'.IsLocallyNoetherian] [CompactSpace W']
    [EssentiallySmall.{w₄} W'.Coh] (m : W ⟶ W') (k' : W' ⟶ X) [IsClosedImmersion m]
    [IsClosedImmersion k'] (h : ker (m ≫ k') ≤ ker i ⊔ ker j) :
    cohK0Pushforward m (derivedIntersectionClass hX i j (m ≫ k') h : CohK0 W) =
      (derivedIntersectionClass hX i j k' ((ker_le_ker_comp m k').trans h) : CohK0 W') := by
  rw [derivedIntersectionClass, cohK0Pushforward_cohK0TorPairing, derivedIntersectionClass]

end Coherent

/-! ### Products with the class of the whole formal scheme -/

section Noetherian

variable {X Y Z : FormalScheme.{u}} [X.IsLocallyNoetherian] [CompactSpace X]
  [HasDerivedCategory.{w} X.Modules] [X.IsRegular] [Y.IsLocallyNoetherian] [CompactSpace Y]
  [Z.IsLocallyNoetherian] [CompactSpace Z] (hX : X.dim < ⊤) (i : Y ⟶ X) (j : Z ⟶ X)
  [IsClosedImmersion i] [IsClosedImmersion j]

/-- The class of the structure sheaf of `X` is a left unit. -/
@[simp]
theorem cohK0TorPairing_tensorUnit_left [EssentiallySmall.{w₁} X.Coh] [EssentiallySmall.{w₂} Z.Coh]
    (x : CohK0 Z) :
    cohK0TorPairing hX (𝟙 X) j j le_sup_right (.of (𝟙_ X.Coh) : CohK0 X) x = x := by
  refine (cohK0EquivCohSupported.{w₂, u + 1} j rfl).injective ?_
  have hker : ker (𝟙 X) ≤ ⊥ := (ker_eq_bot_of_isIso (𝟙 X)).le
  -- the module underlying the unit of `X.Coh` is by definition the structure sheaf, and its direct
  -- image along the identity is again the structure sheaf
  have hunit : (cohK0EquivCohSupported (𝟙 X) rfl (.of (𝟙_ X.Coh) : CohK0 X) :
      AbelianK0.{u + 1} (ker (𝟙 X)).cohSupported.FullSubcategory) =
        AbelianK0.map (ObjectProperty.ιOfLE (cohSupported_anti hker))
          (.of ⟨SheafOfModules.unit X.ringCatSheaf, cohSupported_unit⟩ :
            AbelianK0.{u + 1} (⊥ : X.IdealSheafData).cohSupported.FullSubcategory) := by
    rw [cohK0EquivCohSupported_of, AbelianK0.map_of]
    exact AbelianK0.of_congr (ObjectProperty.isoMk _ ((Modules.pushforwardId X).app _))
  rw [cohK0EquivCohSupported_cohK0TorPairing, hunit, torPairing_map_ιOfLE_left _ _ hker,
    torPairing_unit_left, AbelianK0.map_ιOfLE_refl, AddMonoidHom.id_apply]

/-- The class of the structure sheaf of `X` is a right unit. -/
@[simp]
theorem cohK0TorPairing_tensorUnit_right [EssentiallySmall.{w₁} X.Coh]
    [EssentiallySmall.{w₂} Y.Coh] (x : CohK0 Y) :
    cohK0TorPairing hX i (𝟙 X) i le_sup_left x (.of (𝟙_ X.Coh) : CohK0 X) = x := by
  rw [cohK0TorPairing_comm, cohK0TorPairing_tensorUnit_left]

/-- The derived intersection of `X` with `Z` has the class of the structure sheaf of `Z`. -/
@[simp]
theorem derivedIntersectionClass_id_left [EssentiallySmall.{w₁} Z.Coh] :
    derivedIntersectionClass hX (𝟙 X) j j le_sup_right = (.of (𝟙_ Z.Coh) : CohK0 Z) := by
  rw [← cohK0TorPairing_of_tensorUnit_of_tensorUnit.{w, u + 1, w₁, w₁},
    cohK0TorPairing_tensorUnit_left]

/-- The derived intersection of `Y` with `X` has the class of the structure sheaf of `Y`. -/
@[simp]
theorem derivedIntersectionClass_id_right [EssentiallySmall.{w₁} Y.Coh] :
    derivedIntersectionClass hX i (𝟙 X) i le_sup_left = (.of (𝟙_ Y.Coh) : CohK0 Y) := by
  rw [derivedIntersectionClass_comm, derivedIntersectionClass_id_left]

end Noetherian

end TauCeti.FormalScheme
