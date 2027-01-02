/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.DerivedIntersection
public import TauCeti.AlgebraicGeometry.FormalScheme.SchemeOverSpf.EulerDegree

/-!
# The derived Euler–Poincaré pairing on a regular formal scheme

Let `A` be a noetherian adic ring with an ideal of definition `I` such that `A ⧸ I` is Artinian, for
instance a complete discrete valuation ring. Let `Y` and `Z` be closed formal subschemes of a
regular formal scheme `X` of finite dimension, whose intersection `W = Y ∩ Z` is a scheme proper
over `Spf A`. The Tor pairing `K′₀(Y) × K′₀(Z) → K′₀(W)`
(`TauCeti.FormalScheme.cohK0TorPairing`) followed by the Euler degree `deg_W : K′₀(W) → ℤ`
(`TauCeti.FormalScheme.eulerDegree`) is the **derived Euler–Poincaré pairing**

`χ(X, F ⊗ᴸ G) = ∑_{n, m} (-1)^{n+m} ℓ_A Hᵐ(W, Tor_n(i_* F, j_* G))`

of Zhang's Appendix B.1, a symmetric biadditive pairing `K′₀(Y) × K′₀(Z) → ℤ`. Its value on the
structure sheaves is the intersection number `⟨Y, Z⟩_X`. The hypothesis that `W` is a scheme cannot
be dropped: for `Y = Z = V(t)` in `X = Spf ℤ_p⟦t⟧` the intersection is `Spf ℤ_p`, and the lengths
are infinite.

Only `W` has to be a scheme over `Spf A`; no morphism `X ⟶ Spf A` is needed. As for the Tor pairing,
`W` may be any closed subscheme of `X` which contains `Y ∩ Z`, that is, `ker k ≤ ker i ⊔ ker j`
for the three closed immersions, and the value does not depend on the choice
(`TauCeti.FormalScheme.eulerPairing_eq_of_isClosedImmersion`).

By dévissage the Euler degree also extends from coherent modules on `W` to coherent `𝒪_X`-modules
which are only formally supported on `W`, that is, killed by a power of its ideal sheaf. This gives
the pairing on the groups `K₀^Y(X)` with supports, by the Euler degree of the cup product.

## Main definitions

* `TauCeti.FormalScheme.supportedEulerDegree`: the Euler degree on the Grothendieck group of the
  coherent `𝒪_X`-modules formally supported on `W`.
* `TauCeti.FormalScheme.eulerPairing`: the pairing `K′₀(Y) →+ K′₀(Z) →+ ℤ`.
* `TauCeti.FormalScheme.intersectionNumber`: the intersection number `⟨Y, Z⟩_X`.

## Main results

* `TauCeti.FormalScheme.supportedEulerDegree_of_of_ker_le_annihilator_of_isClosedImmersion`: the
  Euler degree of a module formally supported on `W` can be computed on a thickening of `W`.
* `TauCeti.FormalScheme.eulerPairing_of_of`,
  `TauCeti.FormalScheme.exists_eulerPairing_of_of_eq_sum_sum`: the pairing as an alternating sum.
* `TauCeti.FormalScheme.eulerPairing_comm`,
  `TauCeti.FormalScheme.eulerPairing_cohK0TorPairing_left`,
  `TauCeti.FormalScheme.eulerPairing_tensorUnit_left`: symmetry, compatibility with triple
  products, and the pairing with `[𝒪_X]`.
* `TauCeti.FormalScheme.supportedEulerDegree_homologyClass_strictK0Cup`: the Euler degree of the
  homology class of a cup product is the pairing of the homology classes.
* `TauCeti.FormalScheme.eulerPairing_of_cokernel_eq_zero`: a principal effective Cartier
  divisor of `X` is orthogonal to the closed subschemes of `X` proper over `Spf A`.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.1.
* C. Li and W. Zhang, *Kudla–Rapoport cycles and derivatives of local densities*, J. Amer. Math.
  Soc. 35 (2022), 705–797, for the pairing on `K₀` with supports.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  TauCeti.AlgebraicGeometry.Scheme.Modules

universe w w₁ w₂ w₃ w₄ w₅ w₆ u

namespace TauCeti.FormalScheme

open IdealSheafData

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [IsNoetherianRing A] {I : Ideal A} (hI : IsAdic I) [IsArtinianRing (A ⧸ I)]
  {X Y Y' Z Z' U V : FormalScheme.{u}} {W W' : Scheme.{u}} [W.Over (Spec (.of A))]
  [IsProper (W ↘ Spec (.of A))] [AlgebraicGeometry.IsNoetherian W]
  [EssentiallySmall.{w₃} W.toFormalScheme.Coh]
  (f : ofScheme.obj W ⟶ ofSpf A) (hf : toSpec f = W ↘ Spec (.of A))
  (k : W.toFormalScheme ⟶ X) [IsClosedImmersion k]

/-- A morphism `g : W ⟶ W'` of closed subschemes of `X` is a closed immersion. As a morphism of
formal schemes, `ofScheme.map g` has source `ofScheme.obj W`, which agrees with `W.toFormalScheme`
only after unfolding `ofScheme`. This lemma gives it as a morphism from `W.toFormalScheme`, so that
the results on closed immersions of formal schemes can be used to rewrite. -/
private theorem exists_comp_eq_and_eulerDegree_cohK0Pushforward [W'.Over (Spec (.of A))]
    [IsProper (W' ↘ Spec (.of A))] [AlgebraicGeometry.IsNoetherian W']
    [EssentiallySmall.{w₄} W'.toFormalScheme.Coh] (g : W ⟶ W') [g.IsOver (Spec (.of A))]
    (f' : ofScheme.obj W' ⟶ ofSpf A) (hf' : toSpec f' = W' ↘ Spec (.of A))
    (k' : W'.toFormalScheme ⟶ X) [IsClosedImmersion k'] (hk : ofScheme.map g ≫ k' = k) :
    ∃ (g' : W.toFormalScheme ⟶ W'.toFormalScheme) (_ : IsClosedImmersion g'), g' ≫ k' = k ∧
      ∀ x, eulerDegree hI f' hf' (cohK0Pushforward g' x : CohK0 W'.toFormalScheme) =
        eulerDegree hI f hf x := by
  subst hk
  -- the instance is given by hand, since its source is `W.toFormalScheme` and not `ofScheme.obj W`
  have hg : IsClosedImmersion (X := W.toFormalScheme) (Y := W'.toFormalScheme) (ofScheme.map g) :=
    @IsClosedImmersion.of_comp _ _ _ _ k' _ ‹_›
  -- `ofScheme.map g` has by definition the same underlying morphism of locally ringed spaces as `g`
  have : AlgebraicGeometry.IsClosedImmersion g :=
    g.isClosedImmersion_toLRSHom_iff.mp hg.toIsClosedImmersion
  exact ⟨ofScheme.map g, hg, rfl, eulerDegree_cohK0Pushforward hI f hf g f' hf'⟩

/-! ### The Euler degree of a formally supported module -/

section Supported

variable [X.sheaf.IsCoherentRing] {𝒥 𝒦 : X.IdealSheafData}
  [EssentiallySmall.{w₁} 𝒥.cohSupported.FullSubcategory]
  [EssentiallySmall.{w₂} 𝒦.cohSupported.FullSubcategory]
  (h : (ker k).formallySupported = 𝒥.formallySupported)

/-- **The Euler degree of formally supported modules**: the homomorphism `K₀(Coh_W(X)) → ℤ` obtained
from the Euler degree on `K′₀(W)` by dévissage, for a scheme `W` proper over `Spf A` and a closed
immersion `k : W ⟶ X` of formal schemes. Here `Coh_W(X)` is the category of coherent
`𝒪_X`-modules formally supported on `V(𝒥)`, for any ideal sheaf `𝒥` as in `h`, such as
`𝒥 = ker k`. -/
noncomputable def supportedEulerDegree : AbelianK0 𝒥.cohSupported.FullSubcategory →+ ℤ :=
  (eulerDegree hI f hf).comp (cohK0EquivCohSupported k h).symm.toAddMonoidHom

/-- The Euler degree of a formally supported class is that of its dévissage class in `K′₀(W)`. -/
@[simp]
theorem eulerDegree_cohK0EquivCohSupported_symm (x : AbelianK0 𝒥.cohSupported.FullSubcategory) :
    eulerDegree hI f hf ((cohK0EquivCohSupported k h).symm x) =
      supportedEulerDegree hI f hf k h x :=
  (rfl)

/-- The Euler degree of `k_* x` is that of `x`. -/
@[simp]
theorem supportedEulerDegree_cohK0EquivCohSupported (x : CohK0 W.toFormalScheme) :
    supportedEulerDegree hI f hf k h (cohK0EquivCohSupported k h x) = eulerDegree hI f hf x := by
  rw [← eulerDegree_cohK0EquivCohSupported_symm, AddEquiv.symm_apply_apply]

/-- The Euler degree of a module `F` formally supported on `W` is the sum of those of the coherent
modules `G m` on `W` whose direct images are the factors of a finite filtration of `F`. -/
theorem supportedEulerDegree_of_eq_sum {F : 𝒥.cohSupported.FullSubcategory}
    {P : ObjectProperty X.Modules} {n : ℕ}
    (p : ExactStructure.FiniteFlag (.abelian X.Modules) P F.obj n)
    (G : Fin n → W.toFormalScheme.Coh)
    (e : ∀ m, (Modules.pushforward k).obj (G m).obj ≅ p.piece m) :
    supportedEulerDegree hI f hf k h (.of F) =
      ∑ m, lengthEulerChar A (W.toFormalSchemeModulesEquiv.functor.obj (G m).obj) := by
  rw [← eulerDegree_cohK0EquivCohSupported_symm, cohK0EquivCohSupported_symm_of_eq_sum k h p G e,
    map_sum]
  simp only [eulerDegree_of]

/-- If the ideal sheaf of `W` kills `F`, the Euler degree of `F` is that of the coherent module
`k^* F` on `W`. -/
theorem supportedEulerDegree_of_of_ker_le_annihilator (F : 𝒥.cohSupported.FullSubcategory)
    (hF : ker k ≤ SheafOfModules.annihilator (R := X.sheaf) F.obj) :
    supportedEulerDegree hI f hf k h (.of F) =
      lengthEulerChar A
        (W.toFormalSchemeModulesEquiv.functor.obj ((Modules.pullback k).obj F.obj)) := by
  rw [← eulerDegree_cohK0EquivCohSupported_symm,
    cohK0EquivCohSupported_symm_of_of_ker_le_annihilator k h F hF, eulerDegree_of,
    Coh.pullback_obj_obj]

section Thickening

variable [W'.Over (Spec (.of A))] [IsProper (W' ↘ Spec (.of A))]
  [AlgebraicGeometry.IsNoetherian W'] (g : W ⟶ W') [g.IsOver (Spec (.of A))]
  (f' : ofScheme.obj W' ⟶ ofSpf A) (hf' : toSpec f' = W' ↘ Spec (.of A))
  (k' : W'.toFormalScheme ⟶ X) [IsClosedImmersion k'] (hk : ofScheme.map g ≫ k' = k)

include hk in
/-- **The Euler degree is compatible with enlarging the support**: for closed immersions
`W ⟶ W' ⟶ X` with `W` and `W'` proper over `Spf A`, a class of modules formally supported on `W` has
the same Euler degree if it is regarded as one of modules formally supported on `W'`. -/
theorem supportedEulerDegree_map_ιOfLE
    (h' : (ker k').formallySupported = 𝒦.formallySupported)
    (hle : 𝒥.cohSupported ≤ 𝒦.cohSupported) (x : AbelianK0 𝒥.cohSupported.FullSubcategory) :
    supportedEulerDegree hI f' hf' k' h' (AbelianK0.map (ObjectProperty.ιOfLE hle) x) =
      supportedEulerDegree hI f hf k h x := by
  obtain ⟨g', _, rfl, hdeg⟩ :=
    exists_comp_eq_and_eulerDegree_cohK0Pushforward.{w₃, u + 1} hI f hf k g f' hf' k' hk
  obtain ⟨y, rfl⟩ := (cohK0EquivCohSupported _ h).surjective x
  rw [map_ιOfLE_cohK0EquivCohSupported g' k' h h' hle, supportedEulerDegree_cohK0EquivCohSupported,
    supportedEulerDegree_cohK0EquivCohSupported, hdeg]

omit [AlgebraicGeometry.IsNoetherian W'] in
include hI hf' hk in
/-- **The Euler degree on a thickening.** Let `W ⟶ W' ⟶ X` be closed immersions with `W` and `W'`
proper over `Spf A`, for instance `W = V(𝒥)` and `W' = V(𝒥ⁿ)`. If `F` is formally supported on `W`
and the ideal sheaf of `W'` kills `F`, then the Euler degree of `F` is that of the coherent module
`k'^* F` on `W'`, although `F` need not be the direct image of a module on `W`. -/
theorem supportedEulerDegree_of_of_ker_le_annihilator_of_isClosedImmersion
    (F : 𝒥.cohSupported.FullSubcategory)
    (hF : ker k' ≤ SheafOfModules.annihilator (R := X.sheaf) F.obj) :
    supportedEulerDegree hI f hf k h (.of F) =
      lengthEulerChar A
        (W'.toFormalSchemeModulesEquiv.functor.obj ((Modules.pullback k').obj F.obj)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (W' ↘ Spec (.of A))
  have := QuasiCompact.compactSpace_of_compactSpace (W' ↘ Spec (.of A))
  have : AlgebraicGeometry.IsNoetherian W' := ⟨⟩
  have hle : 𝒥.cohSupported ≤ (ker k').cohSupported := by
    have hker : ker k' ≤ ker k := hk ▸ ker_le_ker_comp (X := W'.toFormalScheme)
      (Z := W.toFormalScheme) (ofScheme.map g) k'
    exact fun G hG ↦ cohSupported_iff.mpr ⟨(cohSupported_iff.mp hG).1,
      formallySupported_anti hker _ (h.ge _ (cohSupported_iff.mp hG).2)⟩
  rw [← supportedEulerDegree_map_ιOfLE (𝒦 := ker k') hI f hf k h g f' hf' k' hk rfl hle,
    AbelianK0.map_of]
  exact supportedEulerDegree_of_of_ker_le_annihilator hI f' hf' k' rfl ⟨F.obj, hle _ F.property⟩ hF

end Thickening

end Supported

/-! ### The pairing -/

section Pairing

variable [X.sheaf.IsCoherentRing] [HasDerivedCategory.{w} X.Modules] [X.IsRegular]
  [Y.IsLocallyNoetherian] [CompactSpace Y] [Z.IsLocallyNoetherian] [CompactSpace Z]
  (hX : X.dim < ⊤) (i : Y ⟶ X) (j : Z ⟶ X) [IsClosedImmersion i] [IsClosedImmersion j]
  [EssentiallySmall.{w₁} Y.Coh] [EssentiallySmall.{w₂} Z.Coh]

/-- **The derived Euler–Poincaré pairing** `K′₀(Y) × K′₀(Z) → ℤ`,
`χ(X, F ⊗ᴸ G) = ∑_{n, m} (-1)^{n+m} ℓ_A Hᵐ(W, Tor_n(i_* F, j_* G))`, for closed immersions `i`, `j`
and `k` of `Y`, `Z` and `W` into a regular formal scheme `X` of finite dimension, such that `W`
contains `Y ∩ Z` and is a scheme proper over `Spf A`. It is the Euler degree of the Tor pairing
(`TauCeti.FormalScheme.cohK0TorPairing`) with values in `K′₀(W)`. -/
noncomputable def eulerPairing (h : ker k ≤ ker i ⊔ ker j) : CohK0 Y →+ CohK0 Z →+ ℤ :=
  (cohK0TorPairing.{w, w₁, w₂, w₃} hX i j k h).compr₂ (eulerDegree hI f hf)

/-- The derived Euler–Poincaré pairing is the Euler degree of the Tor pairing. -/
theorem eulerPairing_apply (h : ker k ≤ ker i ⊔ ker j) (x : CohK0 Y) (y : CohK0 Z) :
    eulerPairing hI f hf k hX i j h x y =
      eulerDegree hI f hf (cohK0TorPairing hX i j k h x y) :=
  (rfl)

/-- `χ(X, F ⊗ᴸ G) = ∑ n ∈ s, (-1)ⁿ χ_A(W, Tor_n(i_* F, j_* G))` for any finite set `s` of degrees
outside which `Tor_n(i_* F, j_* G)` vanishes. These sheaves are read on `W` by restriction. -/
theorem eulerPairing_of_of (h : ker k ≤ ker i ⊔ ker j) (F : Y.Coh) (G : Z.Coh) {s : Finset ℕ}
    (hs : ∀ n ∉ s, IsZero (((derivedTor X.Modules n).obj ((Modules.pushforward i).obj F.obj)).obj
      ((Modules.pushforward j).obj G.obj))) :
    eulerPairing hI f hf k hX i j h (.of F) (.of G) = ∑ n ∈ s, (-1) ^ n *
      lengthEulerChar A (W.toFormalSchemeModulesEquiv.functor.obj ((Modules.pullback k).obj
        (((derivedTor X.Modules n).obj ((Modules.pushforward i).obj F.obj)).obj
          ((Modules.pushforward j).obj G.obj)))) := by
  rw [eulerPairing_apply, cohK0TorPairing_of_of hX i j k h F G hs, map_sum]
  simp only [map_zsmul, eulerDegree_of, smul_eq_mul, Coh.pullback_obj_obj, Coh.tor_obj_obj_obj,
    Coh.pushforward_obj_obj]

/-- **The pairing as a double alternating sum of lengths.** If `X` has dimension at most `d`, then
`χ(X, F ⊗ᴸ G) = ∑_{n ≤ d} ∑_{m < N} (-1)^{n+m} ℓ_A Hᵐ(W, Tor_n(i_* F, j_* G))`, where `N` does not
depend on `F` and `G`. -/
theorem exists_eulerPairing_of_of_eq_sum_sum (h : ker k ≤ ker i ⊔ ker j) {d : ℕ}
    (hd : X.dim ≤ d) : ∃ N : ℕ, ∀ (F : Y.Coh) (G : Z.Coh),
      eulerPairing hI f hf k hX i j h (.of F) (.of G) =
        ∑ n ∈ Finset.range (d + 1), ∑ m ∈ Finset.range N, (-1) ^ (n + m) *
          ((Module.length A (Cohomology (W.toFormalSchemeModulesEquiv.functor.obj
            ((Modules.pullback k).obj
              (((derivedTor X.Modules n).obj ((Modules.pushforward i).obj F.obj)).obj
                ((Modules.pushforward j).obj G.obj)))) m)).toNat : ℤ) := by
  obtain ⟨N, hN⟩ := exists_eulerDegree_of_eq_sum_range hI f hf
  refine ⟨N, fun F G ↦ ?_⟩
  rw [eulerPairing_apply, cohK0TorPairing_of_of (s := Finset.range (d + 1)) hX i j k h F G
    fun n hn ↦ isZero_derivedTor_of_dim_le hd _ _ (by simpa using hn), map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_zsmul, hN, smul_eq_mul, Finset.mul_sum, Coh.pullback_obj_obj, Coh.tor_obj_obj_obj,
    Coh.pushforward_obj_obj, Coh.pushforward_obj_obj]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_add, mul_assoc]

/-- The derived Euler–Poincaré pairing is symmetric. -/
theorem eulerPairing_comm (h : ker k ≤ ker i ⊔ ker j) (x : CohK0 Y) (y : CohK0 Z) :
    eulerPairing hI f hf k hX i j h x y =
      eulerPairing hI f hf k hX j i (h.trans_eq (sup_comm _ _)) y x := by
  rw [eulerPairing_apply, cohK0TorPairing_comm, eulerPairing_apply]

/-- For `Y ⊆ Y'`, the direct image in `K′₀(Y')` of a class of `K′₀(Y)` has the same pairing with the
classes of `K′₀(Z)`. -/
@[simp]
theorem eulerPairing_cohK0Pushforward_left [Y'.IsLocallyNoetherian] [CompactSpace Y']
    [EssentiallySmall.{w₄} Y'.Coh] (m : Y ⟶ Y') (i' : Y' ⟶ X) [IsClosedImmersion m]
    [IsClosedImmersion i'] (h : ker k ≤ ker i' ⊔ ker j) (x : CohK0 Y) (y : CohK0 Z) :
    eulerPairing hI f hf k hX i' j h (cohK0Pushforward m x : CohK0 Y') y =
      eulerPairing hI f hf k hX (m ≫ i') j
        (h.trans (sup_le_sup_right (ker_le_ker_comp m i') _)) x y := by
  rw [eulerPairing_apply, cohK0TorPairing_cohK0Pushforward_left, eulerPairing_apply]

/-- For `Z ⊆ Z'`, the direct image in `K′₀(Z')` of a class of `K′₀(Z)` has the same pairing with the
classes of `K′₀(Y)`. -/
@[simp]
theorem eulerPairing_cohK0Pushforward_right [Z'.IsLocallyNoetherian] [CompactSpace Z']
    [EssentiallySmall.{w₄} Z'.Coh] (m : Z ⟶ Z') (j' : Z' ⟶ X) [IsClosedImmersion m]
    [IsClosedImmersion j'] (h : ker k ≤ ker i ⊔ ker j') (x : CohK0 Y) (y : CohK0 Z) :
    eulerPairing hI f hf k hX i j' h x (cohK0Pushforward m y : CohK0 Z') =
      eulerPairing hI f hf k hX i (m ≫ j')
        (h.trans (sup_le_sup_left (ker_le_ker_comp m j') _)) x y := by
  rw [eulerPairing_apply, cohK0TorPairing_cohK0Pushforward_right, eulerPairing_apply]

/-- **The pairing does not depend on `W`**: it can be computed on a larger closed subscheme `W'` of
`X` proper over `Spf A`. -/
theorem eulerPairing_eq_of_isClosedImmersion [W'.Over (Spec (.of A))]
    [IsProper (W' ↘ Spec (.of A))] [AlgebraicGeometry.IsNoetherian W']
    [EssentiallySmall.{w₄} W'.toFormalScheme.Coh] (g : W ⟶ W') [g.IsOver (Spec (.of A))]
    (f' : ofScheme.obj W' ⟶ ofSpf A) (hf' : toSpec f' = W' ↘ Spec (.of A))
    (k' : W'.toFormalScheme ⟶ X) [IsClosedImmersion k'] (hk : ofScheme.map g ≫ k' = k)
    (h : ker k ≤ ker i ⊔ ker j) (x : CohK0 Y) (y : CohK0 Z) :
    eulerPairing hI f' hf' k' hX i j
        (le_trans (b := ker k) (hk ▸ ker_le_ker_comp (X := W'.toFormalScheme)
          (Z := W.toFormalScheme) (ofScheme.map g) k') h) x y =
      eulerPairing hI f hf k hX i j h x y := by
  obtain ⟨g', _, rfl, hdeg⟩ :=
    exists_comp_eq_and_eulerDegree_cohK0Pushforward.{w₃, w₄} hI f hf k g f' hf' k' hk
  rw [eulerPairing_apply, eulerPairing_apply, ← cohK0Pushforward_cohK0TorPairing hX i j g' k' h,
    hdeg]

/-- The triple pairings agree: `χ((x · y) · z) = χ(x · (y · z))`, for any choice of the closed
formal subschemes `U` and `V` in which the inner products are taken. -/
theorem eulerPairing_cohK0TorPairing_left [Y'.IsLocallyNoetherian] [CompactSpace Y']
    [EssentiallySmall.{w₄} Y'.Coh] [U.IsLocallyNoetherian] [CompactSpace U]
    [EssentiallySmall.{w₅} U.Coh] [V.IsLocallyNoetherian] [CompactSpace V]
    [EssentiallySmall.{w₆} V.Coh] (i' : Y' ⟶ X) (l : U ⟶ X) (m : V ⟶ X) [IsClosedImmersion i']
    [IsClosedImmersion l] [IsClosedImmersion m] (h₁₂ : ker l ≤ ker i ⊔ ker j)
    (h₁₂₃ : ker k ≤ ker l ⊔ ker i') (h₂₃ : ker m ≤ ker j ⊔ ker i') (h₁₂₃' : ker k ≤ ker i ⊔ ker m)
    (x : CohK0 Y) (y : CohK0 Z) (z : CohK0 Y') :
    eulerPairing hI f hf k hX l i' h₁₂₃ (cohK0TorPairing hX i j l h₁₂ x y : CohK0 U) z =
      eulerPairing hI f hf k hX i m h₁₂₃' x (cohK0TorPairing hX j i' m h₂₃ y z : CohK0 V) := by
  rw [eulerPairing_apply, eulerPairing_apply,
    cohK0TorPairing_assoc hX i j k i' l m h₁₂ h₁₂₃ h₂₃ h₁₂₃']

/-- **The pairing on `K₀` with supports.** For the maps `h_Y : K₀^Y(X) → K′₀(Y)` given by the
homology class and dévissage, `deg_W h_W(a ∪ b) = χ(h_Y(a) · h_Z(b))`. -/
theorem supportedEulerDegree_homologyClass_strictK0Cup
    [EssentiallySmall.{w₄} (ker i).strictComplexes.FullSubcategory]
    [EssentiallySmall.{w₅} (ker j).strictComplexes.FullSubcategory]
    [EssentiallySmall.{w₆} (ker k).strictComplexes.FullSubcategory]
    (h : ker k ≤ ker i ⊔ ker j) (x : StrictK0 (ker i)) (y : StrictK0 (ker j)) :
    supportedEulerDegree.{u + 1} hI f hf k rfl (homologyClass _ (strictK0Cup h x y)) =
      eulerPairing hI f hf k hX i j h
        ((cohK0EquivCohSupported.{w₁, u + 1} i rfl).symm (homologyClass _ x))
        ((cohK0EquivCohSupported.{w₂, u + 1} j rfl).symm (homologyClass _ y)) := by
  rw [← eulerDegree_cohK0EquivCohSupported_symm,
    cohK0EquivCohSupported_symm_homologyClass_strictK0Cup hX, eulerPairing_apply]

/-- Let `φ : E ⟶ E` be an injective endomorphism of a coherent `𝒪_X`-module whose cokernel is the
direct image of a coherent module `F` on `Y`. If `Z ⊆ W`, then `[F]` is orthogonal to `K′₀(Z)`. For
instance, `⟨V(t), V(p, t)⟩ = 0` on `Spf ℤ_p⟦t⟧`, although the first Tor sheaf of the structure
sheaves of `V(t)` and `V(p, t)` is not zero. -/
theorem eulerPairing_of_cokernel_eq_zero (h : ker k ≤ ker j) {E : X.Modules}
    [E.IsFinitePresentation] (φ : E ⟶ E) [Mono φ] (F : Y.Coh)
    (e : (Modules.pushforward i).obj F.obj ≅ cokernel φ) (y : CohK0 Z) :
    eulerPairing hI f hf k hX i j (h.trans le_sup_right) (.of F) y = 0 := by
  rw [eulerPairing_apply, cohK0TorPairing_of_cokernel_eq_zero hX i j k h φ F e, map_zero]

end Pairing

/-! ### Intersection numbers -/

section IntersectionNumber

variable [X.sheaf.IsCoherentRing] [HasDerivedCategory.{w} X.Modules] [X.IsRegular]
  [Y.IsLocallyNoetherian] [CompactSpace Y] [Z.IsLocallyNoetherian] [CompactSpace Z]
  (hX : X.dim < ⊤) (i : Y ⟶ X) (j : Z ⟶ X) [IsClosedImmersion i] [IsClosedImmersion j]

/-- **The intersection number** `⟨Y, Z⟩_X = χ(X, 𝒪_Y ⊗ᴸ 𝒪_Z)` of closed formal subschemes `Y` and
`Z` of a regular formal scheme `X` of finite dimension, whose intersection is contained in a closed
subscheme `W` of `X` proper over `Spf A`: the Euler degree of the class of the derived
intersection. -/
noncomputable def intersectionNumber (h : ker k ≤ ker i ⊔ ker j) : ℤ :=
  eulerDegree hI f hf (derivedIntersectionClass hX i j k h)

/-- The Euler degree of the class of the derived intersection is the intersection number. -/
@[simp]
theorem eulerDegree_derivedIntersectionClass (h : ker k ≤ ker i ⊔ ker j) :
    eulerDegree hI f hf (derivedIntersectionClass hX i j k h) =
      intersectionNumber hI f hf k hX i j h :=
  (rfl)

/-- The intersection number is the pairing of the classes of the structure sheaves. -/
@[simp]
theorem eulerPairing_of_tensorUnit_of_tensorUnit [EssentiallySmall.{w₁} Y.Coh]
    [EssentiallySmall.{w₂} Z.Coh] (h : ker k ≤ ker i ⊔ ker j) :
    eulerPairing hI f hf k hX i j h (.of (𝟙_ Y.Coh) : CohK0 Y) (.of (𝟙_ Z.Coh) : CohK0 Z) =
      intersectionNumber hI f hf k hX i j h := by
  rw [eulerPairing_apply, cohK0TorPairing_of_tensorUnit_of_tensorUnit,
    eulerDegree_derivedIntersectionClass]

/-- The intersection number is `∑ n ∈ s, (-1)ⁿ χ_A(W, Tor_n(i_* 𝒪_Y, j_* 𝒪_Z))`, for any finite set
`s` of degrees outside which these Tor sheaves vanish. -/
theorem intersectionNumber_eq_sum (h : ker k ≤ ker i ⊔ ker j) {s : Finset ℕ}
    (hs : ∀ n ∉ s, IsZero (((derivedTor X.Modules n).obj
      ((Modules.pushforward i).obj (𝟙_ Y.Coh).obj)).obj
        ((Modules.pushforward j).obj (𝟙_ Z.Coh).obj))) :
    intersectionNumber hI f hf k hX i j h = ∑ n ∈ s, (-1) ^ n *
      lengthEulerChar A (W.toFormalSchemeModulesEquiv.functor.obj ((Modules.pullback k).obj
        (((derivedTor X.Modules n).obj ((Modules.pushforward i).obj (𝟙_ Y.Coh).obj)).obj
          ((Modules.pushforward j).obj (𝟙_ Z.Coh).obj)))) := by
  rw [← eulerPairing_of_tensorUnit_of_tensorUnit.{w, u + 1, u + 1},
    eulerPairing_of_of hI f hf k hX i j h _ _ hs]

/-- Intersection numbers are symmetric. -/
theorem intersectionNumber_comm (h : ker k ≤ ker i ⊔ ker j) :
    intersectionNumber hI f hf k hX i j h =
      intersectionNumber hI f hf k hX j i (h.trans_eq (sup_comm _ _)) := by
  rw [← eulerDegree_derivedIntersectionClass, derivedIntersectionClass_comm,
    eulerDegree_derivedIntersectionClass]

end IntersectionNumber

/-! ### Pairing with the class of the whole formal scheme -/

section Unit

variable [X.IsLocallyNoetherian] [CompactSpace X] [HasDerivedCategory.{w} X.Modules] [X.IsRegular]
  (hX : X.dim < ⊤) [EssentiallySmall.{w₁} X.Coh]

/-- Pairing with the class of `𝒪_X` is the Euler degree. -/
@[simp]
theorem eulerPairing_tensorUnit_left (x : CohK0 W.toFormalScheme) :
    eulerPairing hI f hf k hX (𝟙 X) k le_sup_right (.of (𝟙_ X.Coh) : CohK0 X) x =
      eulerDegree hI f hf x := by
  rw [eulerPairing_apply, cohK0TorPairing_tensorUnit_left]

/-- Pairing with the class of `𝒪_X` is the Euler degree. -/
@[simp]
theorem eulerPairing_tensorUnit_right (x : CohK0 W.toFormalScheme) :
    eulerPairing hI f hf k hX k (𝟙 X) le_sup_left x (.of (𝟙_ X.Coh) : CohK0 X) =
      eulerDegree hI f hf x := by
  rw [eulerPairing_apply, cohK0TorPairing_tensorUnit_right]

omit [EssentiallySmall.{w₁} X.Coh] in
/-- The intersection number of `X` and `W` is the Euler degree of the structure sheaf of `W`. -/
@[simp]
theorem intersectionNumber_id_left :
    intersectionNumber hI f hf k hX (𝟙 X) k le_sup_right =
      eulerDegree hI f hf (.of (𝟙_ W.toFormalScheme.Coh)) := by
  rw [← eulerDegree_derivedIntersectionClass, derivedIntersectionClass_id_left]

omit [EssentiallySmall.{w₁} X.Coh] in
/-- The intersection number of `W` and `X` is the Euler degree of the structure sheaf of `W`. -/
@[simp]
theorem intersectionNumber_id_right :
    intersectionNumber hI f hf k hX k (𝟙 X) le_sup_left =
      eulerDegree hI f hf (.of (𝟙_ W.toFormalScheme.Coh)) := by
  rw [← eulerDegree_derivedIntersectionClass, derivedIntersectionClass_id_right]

end Unit

end TauCeti.FormalScheme
