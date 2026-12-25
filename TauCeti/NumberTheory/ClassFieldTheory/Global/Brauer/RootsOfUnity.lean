/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.InvariantSum
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import TauCeti.NumberTheory.NumberField.Global.Ideles.RootsOfUnity
import TauCeti.RingTheory.RootsOfUnity.Character

/-!
# The character of the idelic roots of unity attached to a Brauer class

Let `K` be a number field with a primitive `n`-th root of unity `ζ`, and let `b ∈ Br K` with
`n • b = 0`. The local invariants `inv_v b` are killed by `n`, and `ζ` generates the group
`μ_n(K_v)` for every place `v`. So `ζ ↦ e(inv_v b)`, with `e(r) = exp(2πi r)`, is a character of
`μ_n(K_v)`. It is trivial for almost every `v`, and these characters are the local components of a
unique continuous character `ω` of the group `μ_n(𝔸_K)` of `n`-torsion ideles.

The local invariants of `b` have the sum zero, so `ω` is trivial on `μ_n(K)`. The invariants at the
complex places are zero, so `ω` is trivial on `μ_n(K_w)` for complex `w`. These two properties are
the conditions for the extension of `ω` to a Hecke character of finite order. This is a step in the
proof of Tate's theorem `H²(G_K, ℚ/ℤ) = 0`.

For `K = ℚ`, `n = 2` and the class `b` of the Hamilton quaternions, the invariants are `1/2` at
`∞` and at `2`, and zero elsewhere. Then `ω` is the product of the signs of the real and the
`2`-adic component.

## Main declarations

* `TauCeti.ClassFieldTheory.brauerRootsOfUnityCharacter`: the character `ω`.
* `TauCeti.ClassFieldTheory.coe_brauerRootsOfUnityCharacter_apply_ofCompletion` and
  `TauCeti.ClassFieldTheory.coe_brauerRootsOfUnityCharacter_apply_ofAdicCompletion`: its values at
  the local components of `ζ`.
* `TauCeti.ClassFieldTheory.existsUnique_rootsOfUnity_continuousMonoidHom_eq_expCircle`: `ω` is the
  only continuous character with these values.
* `TauCeti.ClassFieldTheory.brauerRootsOfUnityCharacter_apply_eq_one_of_mem_principalSubgroup`: `ω`
  is trivial on the principal ideles.
  `TauCeti.ClassFieldTheory.brauerRootsOfUnityCharacter_apply_algebraMap`
  is the form for an element of `μ_n(K)`.
* `TauCeti.ClassFieldTheory.brauerRootsOfUnityCharacter_apply_ofCompletion_eq_one_of_isComplex`: `ω`
  is trivial at the complex places.

## References

* S. Patrikis, *Variations on a theorem of Tate*, Mem. Amer. Math. Soc. 258 (2019), Theorem 2.1.1.
-/

public section

open Filter IsDedekindDomain NumberField
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {ζ : rootsOfUnity n K} {b : Br K}

/-- The character of `μ_n(K_w)` with the value `e(inv_w b)` at `ζ`, for an infinite place `w`. -/
private noncomputable def infiniteCharacter (hζ : IsPrimitiveRoot ζ n) (hb : n • b = 0)
    (w : InfinitePlace K) : rootsOfUnity n w.Completion →ₜ* Circle :=
  (hζ.restrictRootsOfUnity (f := algebraMap K w.Completion)
    (algebraMap K w.Completion).injective).rootsOfUnityExpCircle
    (r := infiniteInvAt K w b) (by rw [← map_nsmul, hb, map_zero])

/-- The character of `μ_n(K_v)` with the value `e(inv_v b)` at `ζ`, for a finite place `v`. -/
private noncomputable def finiteCharacter (hζ : IsPrimitiveRoot ζ n) (hb : n • b = 0)
    (v : HeightOneSpectrum (𝓞 K)) : rootsOfUnity n (v.adicCompletion K) →ₜ* Circle :=
  (hζ.restrictRootsOfUnity (f := algebraMap K (v.adicCompletion K))
    (algebraMap K (v.adicCompletion K)).injective).rootsOfUnityExpCircle
    (r := finiteInvAt K v b) (by rw [← map_nsmul, hb, map_zero])

omit [NumberField K] in
/-- The value of `infiniteCharacter` at `ζ`. -/
private theorem coe_infiniteCharacter (hζ : IsPrimitiveRoot ζ n) (hb : n • b = 0)
    (w : InfinitePlace K) :
    (infiniteCharacter hζ hb w (restrictRootsOfUnity (algebraMap K w.Completion) n ζ) : ℂ) =
      expCircle (infiniteInvAt K w b) :=
  IsPrimitiveRoot.coe_rootsOfUnityExpCircle_apply_self _ _

/-- The value of `finiteCharacter` at `ζ`. -/
private theorem coe_finiteCharacter (hζ : IsPrimitiveRoot ζ n) (hb : n • b = 0)
    (v : HeightOneSpectrum (𝓞 K)) :
    (finiteCharacter hζ hb v
      (restrictRootsOfUnity (algebraMap K (v.adicCompletion K)) n ζ) : ℂ) =
        expCircle (finiteInvAt K v b) :=
  IsPrimitiveRoot.coe_rootsOfUnityExpCircle_apply_self _ _

/-- The character `finiteCharacter` is trivial at the places outside the support of `b`. -/
private theorem finiteCharacter_eq_one (hζ : IsPrimitiveRoot ζ n) (hb : n • b = 0)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ brauerSupport K b)
    (u : rootsOfUnity n (v.adicCompletion K)) : finiteCharacter hζ hb v u = 1 := by
  refine DFunLike.congr_fun ((hζ.restrictRootsOfUnity (f := algebraMap K (v.adicCompletion K))
    (algebraMap K (v.adicCompletion K)).injective).rootsOfUnity_monoidHom_ext
      (f := (finiteCharacter hζ hb v).toMonoidHom) (g := 1) (Circle.coe_eq_one.1 ?_)) u
  refine (coe_finiteCharacter hζ hb v).trans ?_
  rw [finiteInvAt_eq_zero_of_notMem_brauerSupport K hv, AddChar.map_zero_eq_one]

/-- The characters `finiteCharacter` are trivial at almost every place. -/
private theorem eventually_finiteCharacter_eq_one (hζ : IsPrimitiveRoot ζ n) (hb : n • b = 0) :
    ∀ᶠ v in cofinite, ∀ u, finiteCharacter hζ hb v u = 1 := by
  filter_upwards [(brauerSupport K b).finite_toSet.compl_mem_cofinite] with v hv
  exact finiteCharacter_eq_one hζ hb hv

/-- **The character of the idelic roots of unity attached to a Brauer class.** Let `K` be a number
field, `ζ ∈ μ_n(K)` a primitive `n`-th root of unity and `b ∈ Br K` with `n • b = 0`. This is the
continuous character of the group `μ_n(𝔸_K)` of `n`-torsion ideles with the value `e(inv_v b)` at
the idele that is `ζ` at `v` and `1` elsewhere, for every infinite and every finite place `v`. Here
`e` is the character `r ↦ exp(2πi r)` of `ℚ/ℤ`. By
`TauCeti.ClassFieldTheory.existsUnique_rootsOfUnity_continuousMonoidHom_eq_expCircle`, these values
determine the character. -/
noncomputable def brauerRootsOfUnityCharacter (hζ : IsPrimitiveRoot ζ n) (hb : n • b = 0) :
    rootsOfUnity n 𝔸[K] →ₜ* Circle :=
  IdeleGroup.rootsOfUnityContinuousMonoidHomOfLocal (infiniteCharacter hζ hb)
    (finiteCharacter hζ hb) (eventually_finiteCharacter_eq_one hζ hb)

/-- The value of the character attached to `b` at the component of `ζ` at an infinite place `w` is
`e(inv_w b)`. -/
@[simp]
theorem coe_brauerRootsOfUnityCharacter_apply_ofCompletion (hζ : IsPrimitiveRoot ζ n)
    (hb : n • b = 0) (w : InfinitePlace K) :
    (brauerRootsOfUnityCharacter hζ hb (restrictRootsOfUnity (AdeleRing.ofCompletion (𝓞 K) K w) n
      (restrictRootsOfUnity (algebraMap K w.Completion) n ζ)) : ℂ) =
        expCircle (infiniteInvAt K w b) := by
  rw [brauerRootsOfUnityCharacter,
    IdeleGroup.rootsOfUnityContinuousMonoidHomOfLocal_apply_ofCompletion, coe_infiniteCharacter]

/-- The value of the character attached to `b` at the component of `ζ` at a finite place `v` is
`e(inv_v b)`. -/
@[simp]
theorem coe_brauerRootsOfUnityCharacter_apply_ofAdicCompletion (hζ : IsPrimitiveRoot ζ n)
    (hb : n • b = 0) (v : HeightOneSpectrum (𝓞 K)) :
    (brauerRootsOfUnityCharacter hζ hb
      (restrictRootsOfUnity (AdeleRing.ofAdicCompletion (𝓞 K) K v) n
        (restrictRootsOfUnity (algebraMap K (v.adicCompletion K)) n ζ)) : ℂ) =
          expCircle (finiteInvAt K v b) := by
  rw [brauerRootsOfUnityCharacter,
    IdeleGroup.rootsOfUnityContinuousMonoidHomOfLocal_apply_ofAdicCompletion, coe_finiteCharacter]

/-- The character attached to `b` is trivial on `μ_n(K_v)` for every finite place `v` outside the
support of `b`. -/
@[simp]
theorem brauerRootsOfUnityCharacter_apply_ofAdicCompletion_eq_one_of_notMem_brauerSupport
    (hζ : IsPrimitiveRoot ζ n) (hb : n • b = 0) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ brauerSupport K b) (u : rootsOfUnity n (v.adicCompletion K)) :
    brauerRootsOfUnityCharacter hζ hb
      (restrictRootsOfUnity (AdeleRing.ofAdicCompletion (𝓞 K) K v) n u) = 1 := by
  rw [brauerRootsOfUnityCharacter,
    IdeleGroup.rootsOfUnityContinuousMonoidHomOfLocal_apply_ofAdicCompletion,
    finiteCharacter_eq_one hζ hb hv]

/-- A continuous character of `μ_n(𝔸_K)` with the values `e(inv_v b)` at the local components of `ζ`
is the character attached to `b`. -/
theorem eq_brauerRootsOfUnityCharacter (hζ : IsPrimitiveRoot ζ n) (hb : n • b = 0)
    {ω : rootsOfUnity n 𝔸[K] →ₜ* Circle}
    (hinf : ∀ w : InfinitePlace K, (ω (restrictRootsOfUnity (AdeleRing.ofCompletion (𝓞 K) K w) n
      (restrictRootsOfUnity (algebraMap K w.Completion) n ζ)) : ℂ) =
        expCircle (infiniteInvAt K w b))
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K),
      (ω (restrictRootsOfUnity (AdeleRing.ofAdicCompletion (𝓞 K) K v) n
        (restrictRootsOfUnity (algebraMap K (v.adicCompletion K)) n ζ)) : ℂ) =
          expCircle (finiteInvAt K v b)) :
    ω = brauerRootsOfUnityCharacter hζ hb := by
  refine IdeleGroup.rootsOfUnity_continuousMonoidHom_ext (fun w u ↦ ?_) fun v u ↦ ?_
  · let ρ := restrictRootsOfUnity (AdeleRing.ofCompletion (𝓞 K) K w) n
    exact DFunLike.congr_fun ((hζ.restrictRootsOfUnity (f := algebraMap K w.Completion)
      (algebraMap K w.Completion).injective).rootsOfUnity_monoidHom_ext
        (f := ω.toMonoidHom.comp ρ) (g := (brauerRootsOfUnityCharacter hζ hb).toMonoidHom.comp ρ)
        (Circle.ext ((hinf w).trans (
          coe_brauerRootsOfUnityCharacter_apply_ofCompletion hζ hb w).symm))) u
  · let ρ := restrictRootsOfUnity (AdeleRing.ofAdicCompletion (𝓞 K) K v) n
    exact DFunLike.congr_fun ((hζ.restrictRootsOfUnity (f := algebraMap K (v.adicCompletion K))
      (algebraMap K (v.adicCompletion K)).injective).rootsOfUnity_monoidHom_ext
        (f := ω.toMonoidHom.comp ρ) (g := (brauerRootsOfUnityCharacter hζ hb).toMonoidHom.comp ρ)
        (Circle.ext ((hfin v).trans (
          coe_brauerRootsOfUnityCharacter_apply_ofAdicCompletion hζ hb v).symm))) u

/-- There is exactly one continuous character `ω` of the group `μ_n(𝔸_K)` of `n`-torsion ideles with
the value `e(inv_v b)` at the idele that is `ζ` at `v` and `1` elsewhere, for every infinite and
every finite place `v`. It is `TauCeti.ClassFieldTheory.brauerRootsOfUnityCharacter`. -/
theorem existsUnique_rootsOfUnity_continuousMonoidHom_eq_expCircle (hζ : IsPrimitiveRoot ζ n)
    (hb : n • b = 0) :
    ∃! ω : rootsOfUnity n 𝔸[K] →ₜ* Circle,
      (∀ w : InfinitePlace K, (ω (restrictRootsOfUnity (AdeleRing.ofCompletion (𝓞 K) K w) n
        (restrictRootsOfUnity (algebraMap K w.Completion) n ζ)) : ℂ) =
          expCircle (infiniteInvAt K w b)) ∧
      ∀ v : HeightOneSpectrum (𝓞 K),
        (ω (restrictRootsOfUnity (AdeleRing.ofAdicCompletion (𝓞 K) K v) n
          (restrictRootsOfUnity (algebraMap K (v.adicCompletion K)) n ζ)) : ℂ) =
            expCircle (finiteInvAt K v b) :=
  ⟨brauerRootsOfUnityCharacter hζ hb,
    ⟨coe_brauerRootsOfUnityCharacter_apply_ofCompletion hζ hb,
      coe_brauerRootsOfUnityCharacter_apply_ofAdicCompletion hζ hb⟩,
    fun _ h ↦ eq_brauerRootsOfUnityCharacter hζ hb h.1 h.2⟩

/-- **The character attached to a Brauer class is trivial on the principal ideles**, because the
local invariants of `b` have the sum zero. -/
theorem brauerRootsOfUnityCharacter_apply_eq_one_of_mem_principalSubgroup (hζ : IsPrimitiveRoot ζ n)
    (hb : n • b = 0) {ξ : rootsOfUnity n 𝔸[K]}
    (hξ : (ξ : IdeleGroup (𝓞 K) K) ∈ IdeleGroup.principalSubgroup (𝓞 K) K) :
    brauerRootsOfUnityCharacter hζ hb ξ = 1 := by
  have hsum : ∑ w, infiniteInvAt K w b + ∑ v ∈ brauerSupport K b, finiteInvAt K v b = 0 :=
    (add_comm _ _).trans ((sumLocalInv_brLocalization K b subset_rfl).symm.trans
      (sumLocalInv_brLocalization_eq_zero K b))
  -- the value at the principal idele `ζ` is the product of the local values
  have hζω : (brauerRootsOfUnityCharacter hζ hb
      (restrictRootsOfUnity (algebraMap K 𝔸[K]) n ζ) : ℂ) = 1 := by
    rw [IdeleGroup.rootsOfUnity_continuousMonoidHom_apply_algebraMap _
      (fun _ ↦ brauerRootsOfUnityCharacter_apply_ofAdicCompletion_eq_one_of_notMem_brauerSupport
        hζ hb) ζ, Circle.coe_mul, Circle.coe_prod, Circle.coe_prod]
    simp only [coe_brauerRootsOfUnityCharacter_apply_ofCompletion,
      coe_brauerRootsOfUnityCharacter_apply_ofAdicCompletion]
    rw [← AddChar.map_sum_eq_prod, ← AddChar.map_sum_eq_prod, ← AddChar.map_add_eq_mul, hsum,
      AddChar.map_zero_eq_one]
  obtain ⟨x, hx⟩ := hξ
  have hxn : x ∈ rootsOfUnity n K :=
    (mem_rootsOfUnity n x).2 <| IdeleGroup.unitEmbedding_injective (𝓞 K) K <| by
      rw [map_pow, map_one, hx]
      exact (mem_rootsOfUnity n _).1 ξ.property
  obtain rfl : restrictRootsOfUnity (algebraMap K 𝔸[K]) n ⟨x, hxn⟩ = ξ :=
    Subtype.ext ((IdeleGroup.coe_restrictRootsOfUnity_algebraMap _).trans hx)
  exact DFunLike.congr_fun (hζ.rootsOfUnity_monoidHom_ext
    (f := (brauerRootsOfUnityCharacter hζ hb).toMonoidHom.comp
      (restrictRootsOfUnity (algebraMap K 𝔸[K]) n)) (g := 1) (Circle.coe_eq_one.1 hζω)) ⟨x, hxn⟩

/-- The character attached to a Brauer class is trivial on `μ_n(K)`. -/
@[simp]
theorem brauerRootsOfUnityCharacter_apply_algebraMap (hζ : IsPrimitiveRoot ζ n) (hb : n • b = 0)
    (x : rootsOfUnity n K) :
    brauerRootsOfUnityCharacter hζ hb (restrictRootsOfUnity (algebraMap K 𝔸[K]) n x) = 1 :=
  brauerRootsOfUnityCharacter_apply_eq_one_of_mem_principalSubgroup hζ hb
    ⟨x, (IdeleGroup.coe_restrictRootsOfUnity_algebraMap x).symm⟩

/-- **The character attached to a Brauer class is trivial at the complex places**: for a complex
place `w` it is trivial on `μ_n(K_w)`, because `inv_w b = 0`. -/
@[simp]
theorem brauerRootsOfUnityCharacter_apply_ofCompletion_eq_one_of_isComplex
    (hζ : IsPrimitiveRoot ζ n) (hb : n • b = 0) {w : InfinitePlace K} (hw : w.IsComplex)
    (u : rootsOfUnity n w.Completion) :
    brauerRootsOfUnityCharacter hζ hb
      (restrictRootsOfUnity (AdeleRing.ofCompletion (𝓞 K) K w) n u) = 1 := by
  refine DFunLike.congr_fun ((hζ.restrictRootsOfUnity (f := algebraMap K w.Completion)
    (algebraMap K w.Completion).injective).rootsOfUnity_monoidHom_ext
      (f := (brauerRootsOfUnityCharacter hζ hb).toMonoidHom.comp
        (restrictRootsOfUnity (AdeleRing.ofCompletion (𝓞 K) K w) n)) (g := 1)
      (Circle.coe_eq_one.1 ?_)) u
  refine (coe_brauerRootsOfUnityCharacter_apply_ofCompletion hζ hb w).trans ?_
  rw [infiniteInvAt_eq_zero_of_isComplex K w hw, AddChar.map_zero_eq_one]

end TauCeti.ClassFieldTheory
