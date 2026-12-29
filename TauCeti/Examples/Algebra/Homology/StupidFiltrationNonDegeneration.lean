/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Non-degeneration check for the stupid filtration on `[R —1→ R]`

For any nontrivial commutative ring `R`, consider the two-term cochain complex `K = [R —1→ R]`
concentrated in degrees `0` and `1` with differential `id_R`, and its stupid subcomplex
`F¹ K = [0 → R]` in degree `1`. Then `H¹(K) = 0` (`K` is exact at degree `1`), while
`H¹(F¹ K) ≅ R` is nonzero, so the induced map `H¹(F¹ K) → H¹(K)` is not a monomorphism.
This demonstrates the failure of `E₁`-degeneration when `d₁ = id ≠ 0`.

## Main results

* `isZero_homology_one`: `H¹(K)` is zero.
* `not_isZero_stupidTruncOne_homology_one` and `not_mono_homologyMap_one`: `H¹(F¹ K)` is nonzero
  when `R` is nontrivial, so `H¹(F¹ K) → H¹(K)` is not a monomorphism.
-/

public section
open CategoryTheory Limits
namespace TauCeti.Examples.StupidFiltrationNonDegeneration
variable (R : Type*) [CommRing R]

/-- The cochain complex `K = [R —1→ R]` in degrees `0, 1` over `R`. -/
def complex : CochainComplex (ModuleCat R) ℕ where
  X n := match n with
    | 0 => ModuleCat.of R R
    | 1 => ModuleCat.of R R
    | _ + 2 => ModuleCat.of R PUnit
  d i j := match i, j with
    | 0, 1 => 𝟙 (ModuleCat.of R R)
    | _, _ => 0
  shape i j hij := by
    rcases i with _ | i <;> rcases j with _ | _ | j <;> first | rfl | exact (hij rfl).elim
  d_comp_d' i j k _ _ := by
    rcases i with _ | i <;> rcases j with _ | _ | j <;> rcases k with _ | k <;> simp

/-- The stupid truncation `F¹ K = [0 → R]` concentrated in degree `1`. -/
def stupidTruncOne : CochainComplex (ModuleCat R) ℕ where
  X n := match n with
    | 1 => ModuleCat.of R R
    | _ => ModuleCat.of R PUnit
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- The canonical inclusion `F¹ K ⟶ K` (identity in degree `1`, zero in all other degrees). -/
def incl : stupidTruncOne R ⟶ complex R where
  f n := match n with
    | 1 => 𝟙 (ModuleCat.of R R)
    | 0 => 0
    | _ + 2 => 0
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    subst hij'
    rcases i with _ | _ | i <;> (ext; rfl)

/-- `K = [R —1→ R]` is exact at degree `1`, so `H¹(K)` is zero. -/
theorem isZero_homology_one : IsZero ((complex R).homology 1) := by
  have hex : (complex R).ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff' _ 0 1 2
      ((ComplexShape.up ℕ).prev_eq' (rfl : (ComplexShape.up ℕ).Rel 0 1))
      ((ComplexShape.up ℕ).next_eq' (rfl : (ComplexShape.up ℕ).Rel 1 2)),
      ShortComplex.moduleCat_exact_iff]
    exact fun x _ ↦ ⟨x, rfl⟩
  exact hex.isZero_homology

/-- For nontrivial `R`, `H¹(F¹ K)` is isomorphic to `R`, hence nonzero. -/
theorem not_isZero_stupidTruncOne_homology_one [Nontrivial R] :
    ¬IsZero ((stupidTruncOne R).homology 1) := by
  have hiso : (stupidTruncOne R).homology 1 ≅ ModuleCat.of R R :=
    (stupidTruncOne R).homologyIsoSc' 0 1 2
        ((ComplexShape.up ℕ).prev_eq' (rfl : (ComplexShape.up ℕ).Rel 0 1))
        ((ComplexShape.up ℕ).next_eq' (rfl : (ComplexShape.up ℕ).Rel 1 2)) ≪≫
      (ShortComplex.LeftHomologyData.ofZeros _ rfl rfl).homologyIso
  intro hz
  have hzR : IsZero (ModuleCat.of R R) := hz.of_iso hiso.symm
  have h01 : (1 : R) = 0 := by
    have := congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R ↦ f 1) (hzR.eq_of_src (𝟙 _) 0)
    simp at this
  exact one_ne_zero h01
/-- For nontrivial `R`, `H¹(F¹ K) → H¹(K)` is not a monomorphism. -/
theorem not_mono_homologyMap_one [Nontrivial R] :
    ¬Mono (HomologicalComplex.homologyMap (incl R) 1) := fun _ ↦
  not_isZero_stupidTruncOne_homology_one R
    ((isZero_homology_one R).of_mono (HomologicalComplex.homologyMap (incl R) 1))
end TauCeti.Examples.StupidFiltrationNonDegeneration
