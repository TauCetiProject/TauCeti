/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Variety.Invariants

/-!
# Plurigenera of projective space

Let `V` be a vector space of dimension `n + 1 ≥ 2` over a field `k`, and `ℙ(V) = Proj (Sym V)` the
projective space of dimension `n`. Its canonical sheaf is `𝒪(-n-1)`
(`Module.Basis.lineBundleClassMk_canonicalSheaf`), so `ω^{⊗m} ≅ 𝒪(-(n+1)m)`, which has no
nonzero global sections for `m ≥ 1`. Hence every positive plurigenus of `ℙ(V)` vanishes,
`P_m(ℙ(V)) = 0` for `m ≥ 1`; in particular its geometric genus and its Hodge number `h^{n,0}`
vanish. For the projective line this gives `P_m(ℙ¹) = 0` for `m ≥ 1` and `h^{1,0}(ℙ¹) = 0`.

The hypothesis `m ≥ 1` is necessary, since `P_0 = 1` on every smooth projective variety
(`AlgebraicGeometry.Scheme.plurigenus_zero`). So is `dim V ≥ 2`: projective space of dimension
zero is a point, with `ω = 𝒪` and `P_m = 1` for every `m`.

## Main declarations

* `Module.Basis.lineBundleClassMk_objTensorPow_canonicalSheaf`: `[ω^{⊗m}] = [𝒪(-(n+1)m)]` on
  `ℙ(V)`;
* `TauCeti.SymmetricAlgebra.plurigenus_proj_eq_zero`: `P_m(ℙ(V)) = 0` for `m ≥ 1`;
* `TauCeti.SymmetricAlgebra.hodgeNumberZero_proj_eq_zero`: `h^{n,0}(ℙ(V)) = 0`;
* `TauCeti.AlgebraicGeometry.projectiveLine.plurigenus_eq_zero` and
  `TauCeti.AlgebraicGeometry.projectiveLine.hodgeNumberZero_one_eq_zero`: the projective line has
  `P_m = 0` for `m ≥ 1` and `h^{1,0} = 0`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Example II.8.20.1 (the canonical
  sheaf of `ℙⁿ` is `𝒪(-n-1)`, so `p_g(ℙⁿ) = 0`) and Theorem III.5.1 (global sections of `𝒪(d)`).
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

namespace TauCeti.SymmetricAlgebra

universe u

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

local notation "𝒮" => homogeneousSubmodule k V
local notation "ℙ" => Proj (homogeneousSubmodule k V)

/-- On `ℙ(V)` with `dim V = n + 1`, the class of `ω^{⊗m}` is the class of `𝒪(-(n+1)m)`. -/
theorem _root_.Module.Basis.lineBundleClassMk_objTensorPow_canonicalSheaf {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) k V) (m : ℕ) :
    LineBundleClass.mk (((ℙ).canonicalSheaf k).objTensorPow m) =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 (-((n : ℤ) + 1) * m), inferInstance⟩ := by
  rw [LineBundleClass.mk_objTensorPow, b.lineBundleClassMk_canonicalSheaf,
    lineBundleClass_twistingSheaf_eq_zpow, lineBundleClass_twistingSheaf_eq_zpow k V
      (-((n : ℤ) + 1) * m), ← zpow_natCast, ← zpow_mul]

/-- **The positive plurigenera of projective space vanish.** For a vector space `V` of dimension at
least two over `k`, `P_m(ℙ(V)) = 0` for every `m ≥ 1`, since `ω^{⊗m} ≅ 𝒪(-(n+1)m)` has no nonzero
global sections. -/
theorem plurigenus_proj_eq_zero (hV : 2 ≤ finrank k V) {m : ℕ} (hm : m ≠ 0) :
    (ℙ).plurigenus k m = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, finrank k V = n + 1 := ⟨finrank k V - 1, by omega⟩
  let b := Module.finBasisOfFinrankEq k V hn
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.1 (b.lineBundleClassMk_objTensorPow_canonicalSheaf m)
  have hneg : -((n : ℤ) + 1) * m < 0 :=
    mul_neg_of_neg_of_pos (by omega) (by exact_mod_cast Nat.pos_of_ne_zero hm)
  have := subsingleton_cohomology_zero_twistingSheaf_of_neg hneg b
  -- The tensor power formed in `X.Modules` is the underlying sheaf of `objTensorPow`.
  rw [Scheme.plurigenus_def, finrank_cohomology_congr k e 0]
  exact Module.finrank_zero_of_subsingleton

/-- The geometric genus of projective space of dimension at least one is zero. -/
theorem geometricGenus_proj_eq_zero (hV : 2 ≤ finrank k V) : (ℙ).geometricGenus k = 0 :=
  (Scheme.geometricGenus_def k (ℙ)).trans (plurigenus_proj_eq_zero hV one_ne_zero)

omit [FiniteDimensional k V] in
/-- **Projective space has no nonzero top-degree forms**: `h^{n,0}(ℙ(V)) = 0` for
`dim V = n + 1 ≥ 2`. -/
theorem hodgeNumberZero_proj_eq_zero {n : ℕ} (hV : finrank k V = n + 1) (hn : n ≠ 0) :
    (ℙ).hodgeNumberZero k n = 0 := by
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ hV
  have := smoothOfRelativeDimension_proj_of_finrank_eq_succ hV
  rw [Scheme.hodgeNumberZero_eq_geometricGenus k (ℙ) n]
  exact geometricGenus_proj_eq_zero (by omega)

end TauCeti.SymmetricAlgebra

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (k : Type u) [Field k]

/-- **The positive plurigenera of the projective line vanish**: `P_m(ℙ¹) = 0` for `m ≥ 1`, since
`ω_{ℙ¹}^{⊗m} ≅ 𝒪(-2m)`. -/
theorem plurigenus_eq_zero {m : ℕ} (hm : m ≠ 0) : (projectiveLine k).plurigenus k m = 0 :=
  SymmetricAlgebra.plurigenus_proj_eq_zero (by simp) hm

/-- The geometric genus of the projective line is zero. -/
theorem geometricGenus_eq_zero : (projectiveLine k).geometricGenus k = 0 :=
  SymmetricAlgebra.geometricGenus_proj_eq_zero (by simp)

/-- **The projective line has no nonzero global `1`-forms**: `h^{1,0}(ℙ¹) = 0`. -/
theorem hodgeNumberZero_one_eq_zero : (projectiveLine k).hodgeNumberZero k 1 = 0 :=
  SymmetricAlgebra.hodgeNumberZero_proj_eq_zero (by simp) one_ne_zero

end TauCeti.AlgebraicGeometry.projectiveLine
