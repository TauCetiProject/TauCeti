/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.RealProjectivePlane
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedKunneth
public import TauCeti.RingTheory.Regular.Tor
import Mathlib.Data.ZMod.QuotientRing
import TauCeti.CategoryTheory.GradedObject.Monoidal

/-!
# The integral Morse homology of `ℝℙ² × ℝℙ²` in degrees three and above

Let `f` be the moment function on the real projective plane `ℝℙ²` with distinct weights, with an
adapted pseudo-gradient `X` commuting with the sign changes of the homogeneous coordinates and any
orientation data. Its integral Morse homology is `ℤ`, `ℤ/2`, `0` in degrees `0`, `1`, `2`
(`TauCeti.Geometry.Manifold.Morse.Boundary.RealProjectivePlane`). On the product `ℝℙ² × ℝℙ²` take
the separated sum `f ∘ Prod.fst + f ∘ Prod.snd` with the product field `(X, X)` and the product
orientation data. The Künneth sequence of integral Morse homology
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseHomologyKunnethShortComplex_shortExact`)

`0 ⟶ ⨁_{p + q = m + 1} Hₚ ⊗ H_q ⟶ Hₘ₊₁(ℝℙ² × ℝℙ²) ⟶ ⨁_{p + q = m} Tor₁(Hₚ, H_q) ⟶ 0`

computes the product in degrees three and above:

* **Degree three is all `Tor`.** For `n ≥ 3`, every summand `Hₚ ⊗ H_q` with `p + q = n` has a
  factor of degree at least `2`, which vanishes
  (`isZero_tensorObj_homology_signedMorseComplex_projectiveMomentFunction_real_of_three_le`), so the
  homology cross product does not reach degree three, and the map to `Tor` is an isomorphism
  (`isIso_signedMorseHomologyToTor_two_prod_projectiveMomentFunction_real`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`).
  The only nonzero `Tor` summand with `p + q = 2` is `Tor₁(H₁, H₁) = Tor₁(ℤ/2, ℤ/2) = ℤ/2`, so
  `H₃(ℝℙ² × ℝℙ²; ℤ) = ℤ/2`
  (`nonempty_linearEquiv_homology_three_signedMorseComplex_prod_projectiveMomentFunction_real`, in
  the namespace `TauCeti.IsAdaptedPseudoGradient`).
* **Degrees four and above vanish.** For `n ≥ 3` the `Tor` term `⨁_{p + q = n} Tor₁(Hₚ, H_q)`
  vanishes for the same reason
  (`isZero_homologyTor_signedMorseComplex_projectiveMomentFunction_real_of_three_le`), so in every
  degree `n ≥ 4` both outer terms of the sequence vanish and `Hₙ(ℝℙ² × ℝℙ²; ℤ) = 0`
  (`isZero_homology_signedMorseComplex_prod_projectiveMomentFunction_real_of_four_le`, in the
  namespace `TauCeti.IsAdaptedPseudoGradient`); in degree four this is the vanishing of the top
  integral homology of a closed nonorientable four-manifold.

So the integral Morse homology of a product is not the tensor product of the integral Morse
homologies of the factors: here `⨁_{p + q = 3} Hₚ ⊗ H_q = 0` while `H₃ = ℤ/2`. The class lost when
one forms the homology of the factors before taking the product is the `Tor₁` term, which is why the
integral product comparison has to retain `Tor`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `isZero_tensorObj_homology_signedMorseComplex_projectiveMomentFunction_real_of_three_le`,
  `isZero_homologyTor_signedMorseComplex_projectiveMomentFunction_real_of_three_le`: for `n ≥ 3`,
  the cross product term `⨁_{p + q = n} Hₚ ⊗ H_q` and the `Tor` term `⨁_{p + q = n} Tor₁(Hₚ, H_q)`
  vanish.
* `isIso_signedMorseHomologyToTor_two_prod_projectiveMomentFunction_real`: the map from
  `H₃(ℝℙ² × ℝℙ²; ℤ)` to `⨁_{p + q = 2} Tor₁(Hₚ, H_q)` is an isomorphism.
* `nonempty_linearEquiv_homology_three_signedMorseComplex_prod_projectiveMomentFunction_real`:
  `H₃(ℝℙ² × ℝℙ²; ℤ) = ℤ/2`.
* `isZero_homology_signedMorseComplex_prod_projectiveMomentFunction_real_of_four_le`:
  `Hₙ(ℝℙ² × ℝℙ²; ℤ) = 0` for `n ≥ 4`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 2 (the Morse complex of a product and the Künneth
  theorem).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.B (the Künneth formula over `ℤ`, whose `Tor` term computes the homology of products
  of real projective spaces).
-/

public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

variable {w : Fin 3 → ℝ} {X : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}
  (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)
  (hXε : ∀ (ε : Fin 3 → ℤˣ) x,
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ε • ·) x (X x) = X (ε • x))
  (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
  (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)
  (hsq : hX.signedMorseBoundary 𝔬 hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬 hf ℤ = 0)

/-- Every pseudo-gradient adapted to the moment function on `ℝℙ²` is Morse–Smale. -/
local notation "hMS" =>
  isMorseSmale_projectiveMomentFunction_real (Iff.mp isMorse_projectiveMomentFunction_iff hf) hX

/-- The integral Morse complex of `ℝℙ²`. -/
local notation "𝒦" => signedMorseComplex hX 𝔬 hf ℤ hsq

/-- The integral Morse complex of `ℝℙ² × ℝℙ²`, for the separated sum, the product field and the
product orientation data. -/
local notation "𝒫" =>
  signedMorseComplex (hX.prod hX) (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
    (IsMorse.comp_fst_add_comp_snd_chartedSpaceProd hf hf) ℤ
    (IsMorseSmale.signedMorseBoundary_comp_signedMorseBoundary_prod hf hf 𝔬 𝔬 hMS hMS ℤ hsq hsq)

include hXε in
/-- For the integral Morse homology `H` of `ℝℙ²`, `Hₚ ⊗ H_q = 0` as soon as `p ≥ 2` or `q ≥ 2`. -/
private theorem isZero_tensorObj_homology_projectiveMomentFunction_real {p q : ℕ}
    (h : 2 ≤ p ∨ 2 ≤ q) : IsZero ((𝒦).homology p ⊗ (𝒦).homology q) := by
  obtain hp | hq := h
  · exact (tensorRight _).map_isZero <|
      isZero_homology_signedMorseComplex_projectiveMomentFunction_real_of_two_le hX hXε hf 𝔬 hsq hp
  · exact (tensorLeft _).map_isZero <|
      isZero_homology_signedMorseComplex_projectiveMomentFunction_real_of_two_le hX hXε hf 𝔬 hsq hq

include hXε in
/-- For the integral Morse homology `H` of `ℝℙ²`, `Tor₁(Hₚ, H_q) = 0` as soon as `p ≥ 2` or
`q ≥ 2`. -/
private theorem isZero_Tor_homology_projectiveMomentFunction_real {p q : ℕ}
    (h : 2 ≤ p ∨ 2 ≤ q) :
    IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj ((𝒦).homology p)).obj ((𝒦).homology q)) := by
  obtain hp | hq := h
  · exact isZero_Tor_of_isZero_left
      (isZero_homology_signedMorseComplex_projectiveMomentFunction_real_of_two_le hX hXε hf 𝔬 hsq
        hp) _ 1
  · exact ((Tor (ModuleCat.{0} ℤ) 1).obj _).map_isZero <|
      isZero_homology_signedMorseComplex_projectiveMomentFunction_real_of_two_le hX hXε hf 𝔬 hsq hq

include hXε in
/-- **The cross product misses degrees three and above.** For the integral Morse homology `H` of
`ℝℙ²`, the term `⨁_{p + q = n} Hₚ ⊗ H_q` of the Künneth sequence vanishes for `n ≥ 3`, since
`Hₚ = 0` for `p ≥ 2`. -/
theorem isZero_tensorObj_homology_signedMorseComplex_projectiveMomentFunction_real_of_three_le
    {n : ℕ} (hn : 3 ≤ n) :
    IsZero (GradedObject.Monoidal.tensorObj (fun p ↦ (𝒦).homology p) (fun q ↦ (𝒦).homology q) n) :=
  GradedObject.isZero_mapBifunctorMapObj _ _ _ _ fun p q hpq ↦
    isZero_tensorObj_homology_projectiveMomentFunction_real hX hXε hf 𝔬 hsq <| by
      dsimp only at hpq
      omega

include hXε in
/-- **The `Tor` term vanishes in degrees three and above.** For the integral Morse homology `H` of
`ℝℙ²`, the term `⨁_{p + q = n} Tor₁(Hₚ, H_q)` of the Künneth sequence vanishes for `n ≥ 3`, since
`Hₚ = 0` for `p ≥ 2`. -/
theorem isZero_homologyTor_signedMorseComplex_projectiveMomentFunction_real_of_three_le
    {n : ℕ} (hn : 3 ≤ n) : IsZero (homologyTor 𝒦 𝒦 n) :=
  GradedObject.isZero_mapBifunctorMapObj _ _ _ _ fun p q hpq ↦
    isZero_Tor_homology_projectiveMomentFunction_real hX hXε hf 𝔬 hsq <| by
      dsimp only at hpq
      omega

include hXε in
/-- **`H₃(ℝℙ² × ℝℙ²; ℤ)` is all `Tor`.** The map `H₃(ℝℙ² × ℝℙ²; ℤ) ⟶ ⨁_{p + q = 2} Tor₁(Hₚ, H_q)`
of the Künneth sequence of integral Morse homology is an isomorphism, since the cross product term
in degree three vanishes. -/
theorem isIso_signedMorseHomologyToTor_two_prod_projectiveMomentFunction_real :
    IsIso (IsMorseSmale.signedMorseHomologyToTor hMS hMS hf hf 𝔬 𝔬 ℤ hsq hsq 2) :=
  (IsMorseSmale.signedMorseHomologyKunnethShortComplex_shortExact (hXs := hMS) (hYs := hMS)
    (hf := hf) (hg := hf) (𝔬 := 𝔬) (𝔬' := 𝔬) (hsqX := hsq) (hsqY := hsq) 2).isIso_g_iff.2 <|
      isZero_tensorObj_homology_signedMorseComplex_projectiveMomentFunction_real_of_three_le hX hXε
        hf 𝔬 hsq le_rfl

include hXε in
/-- In `⨁_{p + q = 2} Tor₁(Hₚ, H_q)` for the integral Morse homology `H` of `ℝℙ²`, the summand
`Tor₁(H₁, H₁)` is everything, since the other summands have a factor `H₂ = 0`. -/
private theorem isIso_ιMapBifunctorMapObj_homologyTor_projectiveMomentFunction_real :
    IsIso (GradedObject.ιMapBifunctorMapObj (Tor (ModuleCat.{0} ℤ) 1) (fun x ↦ x.1 + x.2)
      (fun p ↦ (𝒦).homology p) (fun q ↦ (𝒦).homology q) 1 1 2 rfl) :=
  GradedObject.isIso_ιMapBifunctorMapObj_of_isZero _ _ _ _ _ fun p q hpq hne ↦
    isZero_Tor_homology_projectiveMomentFunction_real hX hXε hf 𝔬 hsq <| by
      dsimp only at hpq
      by_contra! h
      exact hne (Prod.ext (by omega) (by omega))

include hXε in
/-- **`H₃(ℝℙ² × ℝℙ²; ℤ) = ℤ/2`.** For an adapted pseudo-gradient `X` of the moment function on
the real projective plane which commutes with the sign changes of the homogeneous coordinates, and
every choice of orientations, the integral Morse homology of `ℝℙ² × ℝℙ²` in degree three, for the
separated sum, the product field `(X, X)` and the product orientations, is `ℤ/2`. It is the term
`Tor₁(H₁(ℝℙ²), H₁(ℝℙ²)) = Tor₁(ℤ/2, ℤ/2)` of the Künneth sequence: no cross product reaches it
(`isZero_tensorObj_homology_signedMorseComplex_projectiveMomentFunction_real_of_three_le`). -/
theorem nonempty_linearEquiv_homology_three_signedMorseComplex_prod_projectiveMomentFunction_real :
    Nonempty ((𝒫).homology 3 ≃ₗ[ℤ] ZMod 2) := by
  have := isIso_signedMorseHomologyToTor_two_prod_projectiveMomentFunction_real hX hXε hf 𝔬 hsq
  have := isIso_ιMapBifunctorMapObj_homologyTor_projectiveMomentFunction_real hX hXε hf 𝔬 hsq
  obtain ⟨e⟩ :=
    nonempty_linearEquiv_homology_one_signedMorseComplex_projectiveMomentFunction_real hX hXε hf 𝔬
      hsq
  -- `H₁(ℝℙ²; ℤ) = ℤ/2` is killed by `2` and is the cyclic module `ℤ ⧸ (2)`.
  have htors : Module.IsTorsionBy ℤ ((𝒦).homology 1) ((2 : ℕ) : ℤ) := fun x ↦
    e.injective <| by simp [map_smul, show (2 : ZMod 2) = 0 from rfl]
  let e₂ : (𝒦).homology 1 ≅ ModuleCat.of ℤ (ℤ ⧸ Ideal.span {((2 : ℕ) : ℤ)}) :=
    (e.trans (Int.quotientSpanNatEquivZMod 2).symm.toAddEquiv.toIntLinearEquiv).toModuleIso
  -- `H₃ ≅ ⨁_{p + q = 2} Tor₁(Hₚ, H_q) ≅ Tor₁(H₁, H₁) ≅ Tor₁(H₁, ℤ ⧸ (2)) ≅ H₁ ≅ ℤ/2`.
  exact ⟨(asIso (IsMorseSmale.signedMorseHomologyToTor hMS hMS hf hf 𝔬 𝔬 ℤ hsq hsq 2) ≪≫
    (asIso (GradedObject.ιMapBifunctorMapObj (Tor (ModuleCat.{0} ℤ) 1) (fun x ↦ x.1 + x.2)
      (fun p ↦ (𝒦).homology p) (fun q ↦ (𝒦).homology q) 1 1 2 rfl)).symm ≪≫
    ((Tor (ModuleCat.{0} ℤ) 1).obj _).mapIso e₂ ≪≫
    ModuleCat.torOneQuotientSpanSingletonIsoOfIsTorsionBy
      (IsSMulRegular.of_ne_zero (by norm_num)) htors).toLinearEquiv.trans e⟩

include hXε in
/-- **`Hₙ(ℝℙ² × ℝℙ²; ℤ) = 0` for `n ≥ 4`.** For an adapted pseudo-gradient of the moment function on
the real projective plane which commutes with the sign changes of the homogeneous coordinates, and
every choice of orientations, the integral Morse homology of `ℝℙ² × ℝℙ²` vanishes in every degree
`n ≥ 4`: both outer terms of the Künneth sequence vanish, since each of their summands has a factor
of degree at least two. -/
theorem isZero_homology_signedMorseComplex_prod_projectiveMomentFunction_real_of_four_le {n : ℕ}
    (hn : 4 ≤ n) : IsZero ((𝒫).homology n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS := IsMorseSmale.signedMorseHomologyKunnethShortComplex_shortExact (hXs := hMS)
    (hYs := hMS) (hf := hf) (hg := hf) (𝔬 := 𝔬) (𝔬' := 𝔬) (hsqX := hsq) (hsqY := hsq) (m + 3)
  exact hS.exact.isZero_X₂
    ((isZero_tensorObj_homology_signedMorseComplex_projectiveMomentFunction_real_of_three_le hX hXε
      hf 𝔬 hsq (by omega)).eq_of_src _ _)
    ((isZero_homologyTor_signedMorseComplex_projectiveMomentFunction_real_of_three_le hX hXε hf 𝔬
      hsq (by omega)).eq_of_tgt _ _)

end IsAdaptedPseudoGradient

end TauCeti
