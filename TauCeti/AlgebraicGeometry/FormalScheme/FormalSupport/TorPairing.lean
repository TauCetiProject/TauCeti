/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.StrictComplex.HomologyClass
public import TauCeti.AlgebraicGeometry.FormalScheme.StrictComplex.CupProduct
public import TauCeti.AlgebraicGeometry.FormalScheme.Tor
public import TauCeti.CategoryTheory.GrothendieckGroup.Derived.HomologyClass

import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Basic
import TauCeti.Algebra.Homology.DerivedCategory.Homology.In.Bounded
import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Associator.Basic

/-!
# The Tor pairing on a regular formal scheme

Let `X` be a regular formal scheme of finite dimension whose structure sheaf is coherent, for
instance a regular noetherian formal scheme of finite dimension, and let `Y = V(𝒥)` and `Z = V(𝒦)`
be closed formal subschemes. If `F` and `G` are coherent `𝒪_X`-modules formally supported on `Y` and
`Z`, then the sheaves `Tor_n(F, G)` are coherent and formally supported on `Y ∩ Z = V(𝒥 ⊔ 𝒦)`, and
they vanish for `n > dim X`. The **Tor pairing** is the biadditive map

`K₀(Coh_Y(X)) × K₀(Coh_Z(X)) → K₀(Coh_{Y ∩ Z}(X))`, `[F] · [G] = ∑ n, (-1)ⁿ [Tor_n(F, G)]`,

on the Grothendieck groups of coherent modules with supports
(`TauCeti.FormalScheme.IdealSheafData.torPairing`). As for the cup product
(`TauCeti.FormalScheme.IdealSheafData.strictK0Cup`), the values are taken in `K₀(Coh_W(X))` for any
`W = V(ℒ)` which contains `Y ∩ Z`, that is, for `ℒ ≤ 𝒥 ⊔ 𝒦`.

The sheaf `Tor_n(F, G)` is the homology of the derived tensor product `F ⊗ᴸ G` in degree `-n`, so
`[F] · [G]` is the homology class of `F ⊗ᴸ G`. More generally the pairing sends the homology classes
of bounded objects `K` and `L` of the derived category to that of `K ⊗ᴸ L`
(`TauCeti.FormalScheme.IdealSheafData.torPairing_homologyClass_homologyClass`). Hence the
associativity and unit laws and the symmetry of the pairing follow from those of the derived tensor
product, and the pairing is compatible with the cup product of strict complexes, which are K-flat.

By `TauCeti.AbelianK0.hom_ext` in each variable, a biadditive map on
`K₀(Coh_Y(X)) × K₀(Coh_Z(X))` is determined by its values on the classes of modules.

## Main definitions

* `torPairing hX h`: the Tor pairing `K₀(Coh_Y(X)) →+ K₀(Coh_Z(X)) →+ K₀(Coh_W(X))` for
  `Y ∩ Z ⊆ W`.

## Main results

* `torPairing_of_of`: the values of the pairing on the classes of coherent modules.
* `torPairing_comm`, `torPairing_assoc`, `torPairing_unit_left`,
  `torPairing_unit_right`: symmetry, associativity and the unit `[𝒪_X]`.
* `map_ιOfLE_torPairing`, `torPairing_map_ιOfLE_left`, `torPairing_map_ιOfLE_right`: compatibility
  with the enlargement of supports.
* `homologyClass_strictK0Cup`: the homology class map carries the cup product to the Tor pairing.
* `torPairing_of_of_of_isFiniteLocallyFree_left`: `[F] · [G] = [F ⊗ G]` if `F` is finite locally
  free.
* `torPairing_of_cokernel_self_eq_zero`: the class of the cokernel of an injective endomorphism
  `φ : E ⟶ E`, supported on `Y`, annihilates `K₀(Coh_Z(X))` in `K₀(Coh_W(X))` if `Z ⊆ W`. So the
  self-intersection of a divisor `V(a)` with one global equation `a` is zero.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.1.
* H. Gillet and C. Soulé, *Intersection theory using Adams operations*, Invent. Math. 90 (1987),
  243–277, Section 1.
-/

public section

open CategoryTheory Limits MonoidalCategory DerivedCategory

universe w w₁ w₂ w₃ w₄ w₅ w₆ u

namespace TauCeti.FormalScheme.IdealSheafData

variable {X : FormalScheme.{u}} [X.sheaf.IsCoherentRing] [HasDerivedCategory.{w} X.Modules]
  {𝒥 𝒦 ℒ 𝒜 ℬ 𝒞 : X.IdealSheafData}

omit [X.sheaf.IsCoherentRing] [HasDerivedCategory.{w} X.Modules] in
/-- `Coh_Y(X)` is closed under extensions, as are the coherent modules and the formally supported
ones. -/
private lemma isClosedUnderExtensions_cohSupported (𝒥 : X.IdealSheafData) :
    𝒥.cohSupported.IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ :=
    have h₁ := cohSupported_iff.1 h₁
    have h₃ := cohSupported_iff.1 h₃
    cohSupported_iff.2 ⟨(SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_X₂_of_shortExact
      hS h₁.1 h₃.1, 𝒥.formallySupported.prop_X₂_of_shortExact hS h₁.2 h₃.2⟩

attribute [local instance] isClosedUnderExtensions_cohSupported

/-! ### The derived tensor product of coherent modules with supports -/

section Regular

variable [X.IsRegular]

/-- The derived tensor product of coherent modules `F` and `G` formally supported on `Y = V(𝒥)` and
`Z = V(𝒦)` is bounded, and its homology is coherent and formally supported on every `W = V(ℒ)` which
contains `Y ∩ Z`. -/
theorem bounded_inf_homologyIn_derivedTensor_single_single (hX : X.dim < ⊤) (h : ℒ ≤ 𝒥 ⊔ 𝒦)
    (F G : X.Modules) (hF : 𝒥.cohSupported F) (hG : 𝒦.cohSupported G) :
    (TStructure.t.bounded ⊓ homologyIn ℒ.cohSupported) (((derivedTensor X.Modules).obj
      ((singleFunctor X.Modules 0).obj F)).obj ((singleFunctor X.Modules 0).obj G)) := by
  obtain ⟨d, hd⟩ := dim_lt_top_iff.1 hX
  refine ⟨bounded_iff_exists_finset_isZero_homology.2 ⟨Finset.Icc (-d) 0, fun n hn ↦ ?_⟩,
    (homologyIn_iff _).2 fun n ↦ ?_⟩ <;> obtain h₀ | h₀ := lt_or_ge 0 n
  · exact isZero_homology_derivedTensor_single_single_of_pos F G h₀
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat h₀
    -- `Tor_m` is by definition the homology in degree `-m`
    exact isZero_derivedTor_of_dim_le hd F G (by simpa using hn)
  · exact ObjectProperty.prop_of_isZero _
      (isZero_homology_derivedTensor_single_single_of_pos F G h₀)
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat h₀
    exact cohSupported_anti h _ (cohSupported_sup_derivedTor hF hG m)

/-- The derived tensor product of bounded objects with coherent homology formally supported on
`Y = V(𝒥)` and `Z = V(𝒦)` is bounded, and its homology is coherent and formally supported on every
`W = V(ℒ)` which contains `Y ∩ Z`. -/
theorem bounded_inf_homologyIn_derivedTensor (hX : X.dim < ⊤) (h : ℒ ≤ 𝒥 ⊔ 𝒦)
    {K L : DerivedCategory X.Modules}
    (hK : (TStructure.t.bounded ⊓ homologyIn 𝒥.cohSupported) K)
    (hL : (TStructure.t.bounded ⊓ homologyIn 𝒦.cohSupported) L) :
    (TStructure.t.bounded ⊓ homologyIn ℒ.cohSupported) (((derivedTensor X.Modules).obj K).obj L) :=
  prop_obj_obj_of_bounded_inf_homologyIn _
    (bounded_inf_homologyIn_derivedTensor_single_single hX h) hK hL

variable [EssentiallySmall.{w₁} 𝒥.cohSupported.FullSubcategory]
  [EssentiallySmall.{w₂} 𝒦.cohSupported.FullSubcategory]
  [EssentiallySmall.{w₃} ℒ.cohSupported.FullSubcategory]

/-! ### The pairing -/

/-- **The Tor pairing** `K₀(Coh_Y(X)) × K₀(Coh_Z(X)) → K₀(Coh_W(X))`,
`[F] · [G] = ∑ n, (-1)ⁿ [Tor_n(F, G)]`, on a regular formal scheme of finite dimension, for closed
formal subschemes `Y = V(𝒥)`, `Z = V(𝒦)` and `W = V(ℒ)` with `Y ∩ Z ⊆ W`, that is, `ℒ ≤ 𝒥 ⊔ 𝒦`. -/
noncomputable def torPairing (hX : X.dim < ⊤) (h : ℒ ≤ 𝒥 ⊔ 𝒦) :
    AbelianK0 𝒥.cohSupported.FullSubcategory →+ AbelianK0 𝒦.cohSupported.FullSubcategory →+
      AbelianK0 ℒ.cohSupported.FullSubcategory :=
  AbelianK0.map₂OfTriangulated (derivedTensor X.Modules)
    (bounded_inf_homologyIn_derivedTensor_single_single hX h)

/-- `[F] · [G]` is the homology class of `F ⊗ᴸ G`. -/
theorem torPairing_of_of_eq_homologyClass (hX : X.dim < ⊤) (h : ℒ ≤ 𝒥 ⊔ 𝒦)
    (F : 𝒥.cohSupported.FullSubcategory) (G : 𝒦.cohSupported.FullSubcategory) :
    torPairing hX h (.of F) (.of G) =
      (DerivedCategory.homologyClass (bounded_inf_homologyIn_derivedTensor_single_single hX h
        F.obj G.obj F.property G.property) : AbelianK0 ℒ.cohSupported.FullSubcategory) :=
  AbelianK0.map₂OfTriangulated_of_of _ _ F G

/-- `[F] · [G] = ∑ n ∈ s, (-1)ⁿ [Tor_n(F, G)]`, for any finite set `s` of degrees outside which
`Tor_n(F, G)` vanishes. -/
theorem torPairing_of_of (hX : X.dim < ⊤) (h : ℒ ≤ 𝒥 ⊔ 𝒦)
    (F : 𝒥.cohSupported.FullSubcategory) (G : 𝒦.cohSupported.FullSubcategory) {s : Finset ℕ}
    (hs : ∀ n ∉ s, IsZero (((derivedTor X.Modules n).obj F.obj).obj G.obj)) :
    torPairing hX h (.of F) (.of G) = ∑ n ∈ s, (-1 : ℤ) ^ n •
      (.of ⟨((derivedTor X.Modules n).obj F.obj).obj G.obj,
        cohSupported_anti h _ (cohSupported_sup_derivedTor F.property G.property n)⟩ :
          AbelianK0 ℒ.cohSupported.FullSubcategory) := by
  let e : ℕ ↪ ℤ := ⟨fun n ↦ -n, fun _ _ h ↦ by simpa using h⟩
  rw [torPairing_of_of_eq_homologyClass, DerivedCategory.homologyClass_eq_sum _ (s := s.map e)
    fun n hn ↦ ?_, Finset.sum_map]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    -- `Tor_n` is by definition the homology in degree `-n`
    have hsign : ((-(n : ℤ)).negOnePow : ℤ) = (-1) ^ n := by
      rw [Int.negOnePow_neg]
      simp [Int.negOnePow_def]
    exact congrArg (· • _) hsign
  · obtain h₀ | h₀ := lt_or_ge 0 n
    · exact isZero_homology_derivedTensor_single_single_of_pos F.obj G.obj h₀
    · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat h₀
      exact hs m fun hm ↦ hn (Finset.mem_map_of_mem e hm)

/-- `[F] · [G] = ∑ n ≤ d, (-1)ⁿ [Tor_n(F, G)]` if `X` has dimension at most `d`. -/
theorem torPairing_of_of_of_dim_le (hX : X.dim < ⊤) (h : ℒ ≤ 𝒥 ⊔ 𝒦) {d : ℕ} (hd : X.dim ≤ d)
    (F : 𝒥.cohSupported.FullSubcategory) (G : 𝒦.cohSupported.FullSubcategory) :
    torPairing hX h (.of F) (.of G) = ∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n •
      (.of ⟨((derivedTor X.Modules n).obj F.obj).obj G.obj,
        cohSupported_anti h _ (cohSupported_sup_derivedTor F.property G.property n)⟩ :
          AbelianK0 ℒ.cohSupported.FullSubcategory) :=
  torPairing_of_of hX h F G fun n hn ↦
    isZero_derivedTor_of_dim_le hd F.obj G.obj (by simpa using hn)

/-- **The Tor pairing computes derived tensor products**: it sends the homology classes of `K` and
`L` to that of `K ⊗ᴸ L`. -/
theorem torPairing_homologyClass_homologyClass (hX : X.dim < ⊤) (h : ℒ ≤ 𝒥 ⊔ 𝒦)
    {K L : DerivedCategory X.Modules}
    (hK : (TStructure.t.bounded ⊓ homologyIn 𝒥.cohSupported) K)
    (hL : (TStructure.t.bounded ⊓ homologyIn 𝒦.cohSupported) L)
    (hKL : (TStructure.t.bounded ⊓ homologyIn ℒ.cohSupported)
      (((derivedTensor X.Modules).obj K).obj L)) :
    torPairing hX h (DerivedCategory.homologyClass hK) (DerivedCategory.homologyClass hL) =
      (DerivedCategory.homologyClass hKL : AbelianK0 ℒ.cohSupported.FullSubcategory) :=
  AbelianK0.map₂OfTriangulated_homologyClass_homologyClass _ _ hK hL hKL

omit [X.IsRegular] [EssentiallySmall.{w₂} 𝒦.cohSupported.FullSubcategory]
  [EssentiallySmall.{w₃} ℒ.cohSupported.FullSubcategory] in
/-- The class of a module is the homology class of the module placed in degree zero. -/
private lemma exists_of_eq_homologyClass (F : 𝒥.cohSupported.FullSubcategory) :
    ∃ hF : (TStructure.t.bounded ⊓ homologyIn 𝒥.cohSupported)
        ((singleFunctor X.Modules 0).obj F.obj),
      (.of F : AbelianK0 𝒥.cohSupported.FullSubcategory) = DerivedCategory.homologyClass hF :=
  have hF := (bounded_inf_homologyIn_singleFunctor_obj_iff F.obj 0).2 F.property
  ⟨hF, by simp [DerivedCategory.homologyClass_singleFunctor_obj F.property 0 hF]⟩

/-- The Tor pairing is symmetric. -/
theorem torPairing_comm (hX : X.dim < ⊤) (h : ℒ ≤ 𝒥 ⊔ 𝒦)
    (x : AbelianK0 𝒥.cohSupported.FullSubcategory) (y : AbelianK0 𝒦.cohSupported.FullSubcategory) :
    (torPairing hX h x y : AbelianK0 ℒ.cohSupported.FullSubcategory) =
      torPairing hX (h.trans_eq (sup_comm _ _)) y x := by
  suffices torPairing hX h = (torPairing hX (h.trans_eq (sup_comm _ _))).flip from
    DFunLike.congr_fun (DFunLike.congr_fun this x) y
  refine AbelianK0.hom_ext fun F ↦ AbelianK0.hom_ext fun G ↦ ?_
  rw [AddMonoidHom.flip_apply, torPairing_of_of_eq_homologyClass, torPairing_of_of_eq_homologyClass]
  exact DerivedCategory.homologyClass_congr
    (((derivedTensorBraiding X.Modules).app _).app _) _ _

/-- The Tor pairing is associative, for any choice of the supports in which the products are
taken. -/
theorem torPairing_assoc [EssentiallySmall.{w₄} 𝒜.cohSupported.FullSubcategory]
    [EssentiallySmall.{w₅} ℬ.cohSupported.FullSubcategory]
    [EssentiallySmall.{w₆} 𝒞.cohSupported.FullSubcategory] (hX : X.dim < ⊤)
    (h₁₂ : 𝒜 ≤ 𝒥 ⊔ 𝒦) (h₁₂₃ : 𝒞 ≤ 𝒜 ⊔ ℒ) (h₂₃ : ℬ ≤ 𝒦 ⊔ ℒ) (h₁₂₃' : 𝒞 ≤ 𝒥 ⊔ ℬ)
    (x : AbelianK0 𝒥.cohSupported.FullSubcategory) (y : AbelianK0 𝒦.cohSupported.FullSubcategory)
    (z : AbelianK0 ℒ.cohSupported.FullSubcategory) :
    (torPairing hX h₁₂₃ (torPairing hX h₁₂ x y : AbelianK0 𝒜.cohSupported.FullSubcategory) z :
        AbelianK0 𝒞.cohSupported.FullSubcategory) =
      torPairing hX h₁₂₃' x
        (torPairing hX h₂₃ y z : AbelianK0 ℬ.cohSupported.FullSubcategory) := by
  -- both sides are additive in each variable
  let f : AbelianK0 𝒥.cohSupported.FullSubcategory →+ AbelianK0 𝒦.cohSupported.FullSubcategory →+
      AbelianK0 ℒ.cohSupported.FullSubcategory →+ AbelianK0 𝒞.cohSupported.FullSubcategory :=
    (AddMonoidHom.compHom (torPairing hX h₁₂₃)).comp
      (torPairing (ℒ := 𝒜) hX h₁₂)
  let g : AbelianK0 𝒥.cohSupported.FullSubcategory →+ AbelianK0 𝒦.cohSupported.FullSubcategory →+
      AbelianK0 ℒ.cohSupported.FullSubcategory →+ AbelianK0 𝒞.cohSupported.FullSubcategory :=
    ((AddMonoidHom.compHom.flip (torPairing (ℒ := ℬ) hX h₂₃)).comp
      AddMonoidHom.compHom).comp (torPairing hX h₁₂₃')
  suffices f = g from DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun this x) y) z
  refine AbelianK0.hom_ext fun F ↦ AbelianK0.hom_ext fun G ↦ AbelianK0.hom_ext fun H ↦ ?_
  -- the two sides are by definition the values of `f` and `g`
  change torPairing hX h₁₂₃ (torPairing hX h₁₂ (.of F) (.of G)) (.of H) =
    torPairing hX h₁₂₃' (.of F) (torPairing hX h₂₃ (.of G) (.of H))
  obtain ⟨hF, hF'⟩ := exists_of_eq_homologyClass.{w} F
  obtain ⟨hH, hH'⟩ := exists_of_eq_homologyClass.{w} H
  have hFG := bounded_inf_homologyIn_derivedTensor_single_single hX h₁₂ F.obj G.obj F.property
    G.property
  have hGH := bounded_inf_homologyIn_derivedTensor_single_single hX h₂₃ G.obj H.obj G.property
    H.property
  rw [torPairing_of_of_eq_homologyClass, torPairing_of_of_eq_homologyClass, hF', hH',
    torPairing_homologyClass_homologyClass hX h₁₂₃ hFG hH
      (bounded_inf_homologyIn_derivedTensor hX h₁₂₃ hFG hH),
    torPairing_homologyClass_homologyClass hX h₁₂₃' hF hGH
      (bounded_inf_homologyIn_derivedTensor hX h₁₂₃' hF hGH)]
  exact DerivedCategory.homologyClass_congr
    ((((derivedTensorAssociator X.Modules).app _).app _).app _) _ _

/-! ### Enlargement of supports -/

/-- The Tor pairing with values in a larger support is the image of the Tor pairing. -/
theorem map_ιOfLE_torPairing [EssentiallySmall.{w₄} 𝒜.cohSupported.FullSubcategory]
    (hX : X.dim < ⊤) (h : ℒ ≤ 𝒥 ⊔ 𝒦) (h' : 𝒜 ≤ ℒ)
    (x : AbelianK0 𝒥.cohSupported.FullSubcategory) (y : AbelianK0 𝒦.cohSupported.FullSubcategory) :
    (AbelianK0.map (ObjectProperty.ιOfLE (cohSupported_anti h'))
        (torPairing hX h x y : AbelianK0 ℒ.cohSupported.FullSubcategory) :
      AbelianK0 𝒜.cohSupported.FullSubcategory) = torPairing hX (h'.trans h) x y := by
  suffices (AddMonoidHom.compHom (AbelianK0.map (ObjectProperty.ιOfLE (cohSupported_anti h')))).comp
      (torPairing (ℒ := ℒ) hX h) = torPairing (ℒ := 𝒜) hX (h'.trans h) from
    DFunLike.congr_fun (DFunLike.congr_fun this x) y
  refine AbelianK0.hom_ext fun F ↦ AbelianK0.hom_ext fun G ↦ ?_
  rw [AddMonoidHom.comp_apply, AddMonoidHom.compHom_apply_apply, AddMonoidHom.comp_apply,
    torPairing_of_of_eq_homologyClass, torPairing_of_of_eq_homologyClass,
    DerivedCategory.map_ιOfLE_homologyClass]

/-- The support of the first factor can be enlarged before or after taking the Tor pairing. -/
theorem torPairing_map_ιOfLE_left [EssentiallySmall.{w₄} 𝒜.cohSupported.FullSubcategory]
    (hX : X.dim < ⊤) (h : ℒ ≤ 𝒜 ⊔ 𝒦) (h' : 𝒜 ≤ 𝒥)
    (x : AbelianK0 𝒥.cohSupported.FullSubcategory) (y : AbelianK0 𝒦.cohSupported.FullSubcategory) :
    (torPairing hX h (AbelianK0.map (ObjectProperty.ιOfLE (cohSupported_anti h')) x :
        AbelianK0 𝒜.cohSupported.FullSubcategory) y : AbelianK0 ℒ.cohSupported.FullSubcategory) =
      torPairing hX (h.trans (sup_le_sup_right h' _)) x y := by
  suffices (torPairing hX h).comp (AbelianK0.map (ObjectProperty.ιOfLE (cohSupported_anti h'))) =
      torPairing hX (h.trans (sup_le_sup_right h' _)) from
    DFunLike.congr_fun (DFunLike.congr_fun this x) y
  refine AbelianK0.hom_ext fun F ↦ AbelianK0.hom_ext fun G ↦ ?_
  rw [AddMonoidHom.comp_apply, AbelianK0.map_of, torPairing_of_of_eq_homologyClass,
    torPairing_of_of_eq_homologyClass]

/-- The support of the second factor can be enlarged before or after taking the Tor pairing. -/
theorem torPairing_map_ιOfLE_right [EssentiallySmall.{w₄} 𝒜.cohSupported.FullSubcategory]
    (hX : X.dim < ⊤) (h : ℒ ≤ 𝒥 ⊔ 𝒜) (h' : 𝒜 ≤ 𝒦)
    (x : AbelianK0 𝒥.cohSupported.FullSubcategory) (y : AbelianK0 𝒦.cohSupported.FullSubcategory) :
    (torPairing hX h x (AbelianK0.map (ObjectProperty.ιOfLE (cohSupported_anti h')) y :
        AbelianK0 𝒜.cohSupported.FullSubcategory) : AbelianK0 ℒ.cohSupported.FullSubcategory) =
      torPairing hX (h.trans (sup_le_sup_left h' _)) x y := by
  rw [torPairing_comm, torPairing_map_ιOfLE_left _ _ h', torPairing_comm]

/-! ### Special values -/

/-- The class of the structure sheaf is a left unit for the Tor pairing. -/
@[simp]
theorem torPairing_unit_left
    [EssentiallySmall.{w₄} (⊥ : X.IdealSheafData).cohSupported.FullSubcategory]
    (hX : X.dim < ⊤) (h : ℒ ≤ ⊥ ⊔ 𝒥) (x : AbelianK0 𝒥.cohSupported.FullSubcategory) :
    torPairing hX h (.of ⟨SheafOfModules.unit X.ringCatSheaf, cohSupported_unit⟩ :
        AbelianK0 (⊥ : X.IdealSheafData).cohSupported.FullSubcategory) x =
      (AbelianK0.map (ObjectProperty.ιOfLE (cohSupported_anti (h.trans_eq (bot_sup_eq _)))) x :
        AbelianK0 ℒ.cohSupported.FullSubcategory) := by
  refine DFunLike.congr_fun (AbelianK0.hom_ext fun F ↦ ?_) x
  obtain ⟨hF, hF'⟩ := exists_of_eq_homologyClass.{w}
    ((ObjectProperty.ιOfLE (cohSupported_anti (h.trans_eq (bot_sup_eq _)))).obj F)
  rw [AbelianK0.map_of, torPairing_of_of_eq_homologyClass, hF']
  -- the unit of the tensor product of `𝒪_X`-modules is by definition the structure sheaf
  exact DerivedCategory.homologyClass_congr ((derivedTensorLeftUnitor X.Modules).app _) _ _

/-- The class of the structure sheaf is a right unit for the Tor pairing. -/
@[simp]
theorem torPairing_unit_right
    [EssentiallySmall.{w₄} (⊥ : X.IdealSheafData).cohSupported.FullSubcategory]
    (hX : X.dim < ⊤) (h : ℒ ≤ 𝒥 ⊔ ⊥) (x : AbelianK0 𝒥.cohSupported.FullSubcategory) :
    torPairing hX h x (.of ⟨SheafOfModules.unit X.ringCatSheaf, cohSupported_unit⟩ :
        AbelianK0 (⊥ : X.IdealSheafData).cohSupported.FullSubcategory) =
      (AbelianK0.map (ObjectProperty.ιOfLE (cohSupported_anti (h.trans_eq (sup_bot_eq _)))) x :
        AbelianK0 ℒ.cohSupported.FullSubcategory) := by
  rw [torPairing_comm, torPairing_unit_left]

/-- `[F] · [G] = [F ⊗ G]` if the higher Tor sheaves of `F` and `G` vanish. -/
theorem torPairing_of_of_of_isZero_derivedTor_succ (hX : X.dim < ⊤) (h : ℒ ≤ 𝒥 ⊔ 𝒦)
    (F : 𝒥.cohSupported.FullSubcategory) (G : 𝒦.cohSupported.FullSubcategory)
    (hs : ∀ n, IsZero (((derivedTor X.Modules (n + 1)).obj F.obj).obj G.obj)) :
    torPairing hX h (.of F) (.of G) =
      (.of ⟨F.obj ⊗ G.obj, cohSupported_anti h _
        (cohSupported_sup_tensorObj F.property G.property)⟩ :
          AbelianK0 ℒ.cohSupported.FullSubcategory) := by
  rw [torPairing_of_of (s := {0}) hX h F G fun n hn ↦ ?_, Finset.sum_singleton, pow_zero, one_smul]
  · exact AbelianK0.of_congr
      (ObjectProperty.isoMk _ (((derivedTorZeroIso X.Modules).app F.obj).app G.obj))
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.notMem_singleton.1 hn)
    exact hs n

/-- `[F] · [G] = [F ⊗ G]` if `F` is finite locally free. -/
theorem torPairing_of_of_of_isFiniteLocallyFree_left (hX : X.dim < ⊤) (h : ℒ ≤ 𝒥 ⊔ 𝒦)
    (F : 𝒥.cohSupported.FullSubcategory) (G : 𝒦.cohSupported.FullSubcategory)
    (hF : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf F.obj) :
    torPairing hX h (.of F) (.of G) =
      (.of ⟨F.obj ⊗ G.obj, cohSupported_anti h _
        (cohSupported_sup_tensorObj F.property G.property)⟩ :
          AbelianK0 ℒ.cohSupported.FullSubcategory) :=
  torPairing_of_of_of_isZero_derivedTor_succ hX h F G
    (SheafOfModules.isZero_derivedTor_succ_of_isFiniteLocallyFree_left (R := X.sheaf) hF G.obj)

/-- `[F] · [G] = [F ⊗ G]` if `G` is finite locally free. -/
theorem torPairing_of_of_of_isFiniteLocallyFree_right (hX : X.dim < ⊤) (h : ℒ ≤ 𝒥 ⊔ 𝒦)
    (F : 𝒥.cohSupported.FullSubcategory) (G : 𝒦.cohSupported.FullSubcategory)
    (hG : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf G.obj) :
    torPairing hX h (.of F) (.of G) =
      (.of ⟨F.obj ⊗ G.obj, cohSupported_anti h _
        (cohSupported_sup_tensorObj F.property G.property)⟩ :
          AbelianK0 ℒ.cohSupported.FullSubcategory) :=
  torPairing_of_of_of_isZero_derivedTor_succ hX h F G
    (SheafOfModules.isZero_derivedTor_succ_of_isFiniteLocallyFree_right (R := X.sheaf) F.obj hG)

/-- Let `φ : E ⟶ E` be an injective endomorphism of a coherent module whose cokernel is formally
supported on `Y`. The class of the cokernel annihilates `K₀(Coh_Z(X))` in `K₀(Coh_W(X))` whenever
`Z ⊆ W`. For `φ` the multiplication by a function `a` on `𝒪_X` which is not a zero divisor and
`Y = Z = W = V(a)`, this says that `[𝒪_X ⧸ a]` has square zero in `K₀(Coh_{V(a)}(X))`. -/
theorem torPairing_of_cokernel_self_eq_zero (hX : X.dim < ⊤) (h : ℒ ≤ 𝒦) {E : X.Modules}
    [E.IsFinitePresentation] (φ : E ⟶ E) [Mono φ] (hφ : 𝒥.cohSupported (cokernel φ))
    (y : AbelianK0 𝒦.cohSupported.FullSubcategory) :
    (torPairing hX (h.trans le_sup_right)
      (.of ⟨cokernel φ, hφ⟩ : AbelianK0 𝒥.cohSupported.FullSubcategory) y :
        AbelianK0 ℒ.cohSupported.FullSubcategory) = 0 := by
  have hE : (⊥ : X.IdealSheafData).cohSupported E := cohSupported_iff.2 ⟨inferInstance, by simp⟩
  let S : ShortComplex (⊥ : X.IdealSheafData).cohSupported.FullSubcategory :=
    .mk (X₁ := ⟨E, hE⟩) (X₂ := ⟨E, hE⟩) (X₃ := ⟨cokernel φ, cohSupported_anti bot_le _ hφ⟩)
      (ObjectProperty.homMk φ) (ObjectProperty.homMk (cokernel.π φ))
      (ObjectProperty.hom_ext _ (cokernel.condition φ))
  have hS : S.ShortExact := .of_map (ObjectProperty.ι _)
    (.mk (S := .mk φ (cokernel.π φ) (cokernel.condition φ)) (ShortComplex.exact_cokernel φ))
  have h₀ : (.of S.X₃ :
      AbelianK0.{u + 1} (⊥ : X.IdealSheafData).cohSupported.FullSubcategory) = 0 :=
    left_eq_add.1 (AbelianK0.of_shortExact hS)
  rw [← torPairing_map_ιOfLE_left.{w, w₁, w₂, w₃, u + 1} hX (𝒜 := ⊥) (h.trans le_sup_right) bot_le,
    AbelianK0.map_of]
  -- `ιOfLE` keeps the underlying module, so the class of `coker φ` with full support is `[S.X₃]`
  exact (congrArg (torPairing hX _ · y) h₀).trans (by rw [map_zero, zero_apply])

end Regular

/-! ### Comparison with the cup product -/

section Cup

/-- The object of the derived category given by a strict complex with support in `Y = V(𝒥)` is
bounded, with homology in `Coh_Y(X)`. -/
theorem bounded_inf_homologyIn_Q_obj {E : CochainComplex X.Modules ℤ} (hE : 𝒥.strictComplexes E) :
    (TStructure.t.bounded ⊓ homologyIn 𝒥.cohSupported) (DerivedCategory.Q.obj E) := by
  obtain ⟨s, hs⟩ := exists_finset_isZero_homology hE
  exact ⟨bounded_iff_exists_finset_isZero_homology.2 ⟨s, fun n hn ↦
    (hs n hn).of_iso ((homologyFunctorFactors X.Modules n).app E)⟩, (homologyIn_iff _).2 fun n ↦
      𝒥.cohSupported.prop_of_iso ((homologyFunctorFactors X.Modules n).app E).symm
        (cohSupported_homology hE n)⟩

variable [EssentiallySmall.{w₁} 𝒥.strictComplexes.FullSubcategory]
  [EssentiallySmall.{w₂} 𝒥.cohSupported.FullSubcategory]

/-- The homology class of a strict complex is that of the object it defines in the derived
category. -/
theorem homologyClass_of_eq_homologyClass_Q_obj (E : 𝒥.strictComplexes.FullSubcategory) :
    homologyClass 𝒥 (.of E) =
      (DerivedCategory.homologyClass (bounded_inf_homologyIn_Q_obj E.property) :
        AbelianK0 𝒥.cohSupported.FullSubcategory) := by
  obtain ⟨s, hs⟩ := exists_finset_isZero_homology E.property
  rw [homologyClass_of E hs, DerivedCategory.homologyClass_eq_sum _ fun n hn ↦
    (hs n hn).of_iso ((homologyFunctorFactors X.Modules n).app E.obj)]
  exact Finset.sum_congr rfl fun n _ ↦ congrArg _ (AbelianK0.of_congr
    (ObjectProperty.isoMk _ ((homologyFunctorFactors X.Modules n).app E.obj).symm))

variable [EssentiallySmall.{w₃} 𝒦.strictComplexes.FullSubcategory]
  [EssentiallySmall.{w₄} 𝒦.cohSupported.FullSubcategory]
  [EssentiallySmall.{w₅} ℒ.strictComplexes.FullSubcategory]
  [EssentiallySmall.{w₆} ℒ.cohSupported.FullSubcategory]

/-- **The homology class map carries the cup product to the Tor pairing**: for `a` in `K₀^Y(X)` and
`b` in `K₀^Z(X)`, the homology class of `a ∪ b` is the Tor pairing of those of `a` and `b`. -/
theorem homologyClass_strictK0Cup [X.IsRegular] (hX : X.dim < ⊤) (h : ℒ ≤ 𝒥 ⊔ 𝒦)
    (x : StrictK0 𝒥) (y : StrictK0 𝒦) :
    homologyClass ℒ (strictK0Cup h x y) =
      (torPairing hX h (homologyClass 𝒥 x : AbelianK0 𝒥.cohSupported.FullSubcategory)
        (homologyClass 𝒦 y : AbelianK0 𝒦.cohSupported.FullSubcategory) :
          AbelianK0 ℒ.cohSupported.FullSubcategory) := by
  obtain ⟨E, rfl⟩ := QuasiIsoK0.of_surjective x
  obtain ⟨F, rfl⟩ := QuasiIsoK0.of_surjective y
  have hE := bounded_inf_homologyIn_Q_obj E.property
  have hF := bounded_inf_homologyIn_Q_obj F.property
  have := isKFlat_of_strictComplexes E.property
  rw [strictK0Cup_of_of, homologyClass_of_eq_homologyClass_Q_obj,
    homologyClass_of_eq_homologyClass_Q_obj, homologyClass_of_eq_homologyClass_Q_obj,
    torPairing_homologyClass_homologyClass hX h hE hF
      (bounded_inf_homologyIn_derivedTensor hX h hE hF)]
  exact DerivedCategory.homologyClass_congr
    (CochainComplex.derivedTensorKFlatLeftIso E.obj F.obj).symm _ _

end Cup

end TauCeti.FormalScheme.IdealSheafData
