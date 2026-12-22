/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalInvariant
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import TauCeti.NumberTheory.NumberField.Global.Ideles.RootsOfUnity
import TauCeti.RingTheory.RootsOfUnity.Basic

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

## Main results

* `TauCeti.ClassFieldTheory.existsUnique_rootsOfUnity_continuousMonoidHom_eq_expCircle`: existence
  and uniqueness of `ω`.
* `TauCeti.ClassFieldTheory.rootsOfUnity_continuousMonoidHom_eq_one_of_mem_principalSubgroup`: `ω`
  is trivial on the principal ideles.
* `TauCeti.ClassFieldTheory.rootsOfUnity_continuousMonoidHom_eq_one_of_isComplex`: `ω` is trivial at
  the complex places.

## References

* S. Patrikis, *Variations on a theorem of Tate*, Mem. Amer. Math. Soc. 258 (2019), Theorem 2.1.1.
-/

public section

open Filter IsDedekindDomain NumberField
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.ClassFieldTheory

section Generator

variable {n : ℕ} [NeZero n] {L : Type*} [CommRing L] [IsDomain L] {ζ : rootsOfUnity n L}

/-- A primitive `n`-th root of unity in a domain generates the group of `n`-th roots of unity. -/
private theorem mem_zpowers_of_isPrimitiveRoot (hζ : IsPrimitiveRoot ζ n) (x : rootsOfUnity n L) :
    x ∈ Subgroup.zpowers ζ := by
  have hx : (x : Lˣ) ∈ Subgroup.zpowers (ζ : Lˣ) := by
    rw [(IsPrimitiveRoot.coe_submonoidClass_iff.2 hζ).zpowers_eq]
    exact x.property
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hx
  exact Subgroup.mem_zpowers_iff.2 ⟨k, Subtype.ext hk⟩

/-- Two homomorphisms on the `n`-th roots of unity of a domain are equal if they agree at a
primitive root. -/
private theorem apply_eq_apply_of_isPrimitiveRoot (hζ : IsPrimitiveRoot ζ n)
    (χ χ' : rootsOfUnity n L →* Circle) (h : χ ζ = χ' ζ) (x : rootsOfUnity n L) : χ x = χ' x :=
  DFunLike.congr_fun
    ((MonoidHom.eq_iff_eq_on_generator (mem_zpowers_of_isPrimitiveRoot hζ) χ χ').2 h) x

/-- A homomorphism to the circle on the `n`-th roots of unity of a domain is trivial if its value at
a primitive root is `1`. -/
private theorem apply_eq_one_of_isPrimitiveRoot (hζ : IsPrimitiveRoot ζ n)
    (χ : rootsOfUnity n L →* Circle) (h : (χ ζ : ℂ) = 1) (x : rootsOfUnity n L) : χ x = 1 :=
  apply_eq_apply_of_isPrimitiveRoot hζ χ 1 (Circle.coe_eq_one.1 h) x

/-- For `r ∈ ℚ/ℤ` with `n • r = 0`, there is a continuous character of the `n`-th roots of unity of
a Hausdorff domain with the value `e(r)` at a given primitive root. -/
private theorem exists_continuousMonoidHom_apply_eq_expCircle [TopologicalSpace L] [T2Space L]
    (hζ : IsPrimitiveRoot ζ n) {r : AddCircle (1 : ℚ)} (hr : n • r = 0) :
    ∃ χ : rootsOfUnity n L →ₜ* Circle, (χ ζ : ℂ) = expCircle r := by
  have hmem : expCircle r ∈ Metric.sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.2 (norm_expCircle r)
  obtain ⟨c, hcr⟩ : ∃ c : Circle, (c : ℂ) = expCircle r :=
    ⟨(⟨expCircle r, hmem⟩ : Submonoid.unitSphere ℂ), rfl⟩
  have hc : c ^ n = 1 := Circle.ext <| by
    rw [Circle.coe_pow, hcr, ← AddChar.map_nsmul_eq_pow, hr, AddChar.map_zero_eq_one,
      Circle.coe_one]
  have hord : orderOf c ∣ orderOf ζ := by
    rw [← hζ.eq_orderOf]
    exact orderOf_dvd_of_pow_eq_one hc
  let χ := monoidHomOfForallMemZpowers (mem_zpowers_of_isPrimitiveRoot hζ) hord
  have hχ : χ ζ = c :=
    monoidHomOfForallMemZpowers_apply_gen (mem_zpowers_of_isPrimitiveRoot hζ) hord
  exact ⟨⟨χ, continuous_of_discreteTopology⟩, (congrArg (fun z : Circle ↦ (z : ℂ)) hχ).trans hcr⟩

end Generator

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {ζ : rootsOfUnity n K}

/-- **The character of the idelic roots of unity attached to a Brauer class.** Let `K` be a number
field, `ζ ∈ μ_n(K)` a primitive `n`-th root of unity and `b ∈ Br K` with `n • b = 0`. There is
exactly one continuous character `ω` of the group `μ_n(𝔸_K)` of `n`-torsion ideles with the value
`e(inv_v b)` at the idele that is `ζ` at `v` and `1` elsewhere, for every infinite and every finite
place `v`. Here `e` is the character `r ↦ exp(2πi r)` of `ℚ/ℤ`. -/
theorem existsUnique_rootsOfUnity_continuousMonoidHom_eq_expCircle (hζ : IsPrimitiveRoot ζ n)
    {b : Br K} (hb : n • b = 0) :
    ∃! ω : rootsOfUnity n 𝔸[K] →ₜ* Circle,
      (∀ w : InfinitePlace K, (ω (restrictRootsOfUnity (AdeleRing.ofCompletion (𝓞 K) K w) n
        (restrictRootsOfUnity (algebraMap K w.Completion) n ζ)) : ℂ) =
          expCircle (infiniteInvAt K w b)) ∧
      ∀ v : HeightOneSpectrum (𝓞 K),
        (ω (restrictRootsOfUnity (AdeleRing.ofAdicCompletion (𝓞 K) K v) n
          (restrictRootsOfUnity (algebraMap K (v.adicCompletion K)) n ζ)) : ℂ) =
            expCircle (finiteInvAt K v b) := by
  have hinf (w : InfinitePlace K) := hζ.map_of_injective
    (restrictRootsOfUnity_injective (algebraMap K w.Completion) n
      (algebraMap K w.Completion).injective)
  have hfin (v : HeightOneSpectrum (𝓞 K)) := hζ.map_of_injective
    (restrictRootsOfUnity_injective (algebraMap K (v.adicCompletion K)) n
      (algebraMap K (v.adicCompletion K)).injective)
  choose χ hχ using fun w : InfinitePlace K ↦
    exists_continuousMonoidHom_apply_eq_expCircle (hinf w) (r := infiniteInvAt K w b)
      (by rw [← map_nsmul, hb, map_zero])
  choose ψ hψ using fun v : HeightOneSpectrum (𝓞 K) ↦
    exists_continuousMonoidHom_apply_eq_expCircle (hfin v) (r := finiteInvAt K v b)
      (by rw [← map_nsmul, hb, map_zero])
  have hψ_one : ∀ᶠ v in cofinite, ∀ u, ψ v u = 1 := by
    filter_upwards [(brauerSupport K b).finite_toSet.compl_mem_cofinite] with v hv
    refine apply_eq_one_of_isPrimitiveRoot (hfin v) (ψ v).toMonoidHom ((hψ v).trans ?_)
    rw [finiteInvAt_eq_zero_of_notMem_brauerSupport K hv, AddChar.map_zero_eq_one]
  obtain ⟨ω, ⟨hωχ, hωψ⟩, hω⟩ :=
    IdeleGroup.existsUnique_rootsOfUnity_continuousMonoidHom χ ψ hψ_one
  refine ⟨ω, ⟨fun w ↦ by rw [hωχ, hχ], fun v ↦ by rw [hωψ, hψ]⟩, fun ω' h ↦
    hω ω' ⟨fun w u ↦ ?_, fun v u ↦ ?_⟩⟩
  · exact apply_eq_apply_of_isPrimitiveRoot (hinf w)
      (ω'.toMonoidHom.comp (restrictRootsOfUnity (AdeleRing.ofCompletion (𝓞 K) K w) n))
      (χ w).toMonoidHom (Circle.ext ((h.1 w).trans (hχ w).symm)) u
  · exact apply_eq_apply_of_isPrimitiveRoot (hfin v)
      (ω'.toMonoidHom.comp (restrictRootsOfUnity (AdeleRing.ofAdicCompletion (𝓞 K) K v) n))
      (ψ v).toMonoidHom (Circle.ext ((h.2 v).trans (hψ v).symm)) u

/-- **The character attached to a Brauer class is trivial on the principal ideles.** Let `ζ` be a
primitive `n`-th root of unity in the number field `K`, and let `ω` be a continuous character of
`μ_n(𝔸_K)` with the values `e(inv_v b)` at the local components of `ζ`, for a class `b ∈ Br K`. Then
`ω` is trivial on `μ_n(K)`, because the local invariants of `b` have the sum zero. -/
theorem rootsOfUnity_continuousMonoidHom_eq_one_of_mem_principalSubgroup
    (hζ : IsPrimitiveRoot ζ n) {b : Br K} {ω : rootsOfUnity n 𝔸[K] →ₜ* Circle}
    (hinf : ∀ w : InfinitePlace K, (ω (restrictRootsOfUnity (AdeleRing.ofCompletion (𝓞 K) K w) n
      (restrictRootsOfUnity (algebraMap K w.Completion) n ζ)) : ℂ) =
        expCircle (infiniteInvAt K w b))
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K),
      (ω (restrictRootsOfUnity (AdeleRing.ofAdicCompletion (𝓞 K) K v) n
        (restrictRootsOfUnity (algebraMap K (v.adicCompletion K)) n ζ)) : ℂ) =
          expCircle (finiteInvAt K v b))
    {ξ : rootsOfUnity n 𝔸[K]}
    (hξ : (ξ : IdeleGroup (𝓞 K) K) ∈ IdeleGroup.principalSubgroup (𝓞 K) K) : ω ξ = 1 := by
  -- `ω` is trivial at the finite places where the invariant is zero
  have hS (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ brauerSupport K b) :=
    apply_eq_one_of_isPrimitiveRoot (hζ.map_of_injective
      (restrictRootsOfUnity_injective (algebraMap K (v.adicCompletion K)) n
        (algebraMap K (v.adicCompletion K)).injective))
      (ω.toMonoidHom.comp (restrictRootsOfUnity (AdeleRing.ofAdicCompletion (𝓞 K) K v) n))
      ((hfin v).trans <| by
        rw [finiteInvAt_eq_zero_of_notMem_brauerSupport K hv, AddChar.map_zero_eq_one])
  have hsum : ∑ w, infiniteInvAt K w b + ∑ v ∈ brauerSupport K b, finiteInvAt K v b = 0 := by
    have h : ∑ᶠ v, finiteInvAt K v b = ∑ v ∈ brauerSupport K b, finiteInvAt K v b :=
      finsum_eq_sum_of_support_subset _ fun v hv ↦ (mem_brauerSupport K).2 hv
    rw [add_comm, ← h, finsum_finiteInvAt_add_sum_infiniteInvAt_eq_zero]
  have hprod {ι : Type} (s : Finset ι) (f : ι → Circle) :
      ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) := map_prod Circle.coeHom f s
  have hζω : (ω (restrictRootsOfUnity (algebraMap K 𝔸[K]) n ζ) : ℂ) = 1 := by
    rw [IdeleGroup.rootsOfUnity_continuousMonoidHom_apply_algebraMap ω hS ζ, Circle.coe_mul,
      hprod, hprod]
    simp only [hinf, hfin]
    rw [← AddChar.map_sum_eq_prod, ← AddChar.map_sum_eq_prod, ← AddChar.map_add_eq_mul, hsum,
      AddChar.map_zero_eq_one]
  obtain ⟨x, hx⟩ := hξ
  have hxn : x ∈ rootsOfUnity n K :=
    (mem_rootsOfUnity n x).2 <| IdeleGroup.unitEmbedding_injective (𝓞 K) K <| by
      rw [map_pow, map_one, hx]
      exact (mem_rootsOfUnity n _).1 ξ.property
  obtain rfl : restrictRootsOfUnity (algebraMap K 𝔸[K]) n ⟨x, hxn⟩ = ξ := Subtype.ext hx
  exact apply_eq_one_of_isPrimitiveRoot hζ
    (ω.toMonoidHom.comp (restrictRootsOfUnity (algebraMap K 𝔸[K]) n)) hζω ⟨x, hxn⟩

/-- **The character attached to a Brauer class is trivial at the complex places.** Let `ζ` be a
primitive `n`-th root of unity in the number field `K` and `w` a complex place. If the value of a
continuous character `ω` of `μ_n(𝔸_K)` at the component of `ζ` at `w` is `e(inv_w b)` for a class
`b ∈ Br K`, then `ω` is trivial on `μ_n(K_w)`, because `inv_w b = 0`. -/
theorem rootsOfUnity_continuousMonoidHom_eq_one_of_isComplex (hζ : IsPrimitiveRoot ζ n)
    {b : Br K} {ω : rootsOfUnity n 𝔸[K] →ₜ* Circle} {w : InfinitePlace K} (hw : w.IsComplex)
    (hω : (ω (restrictRootsOfUnity (AdeleRing.ofCompletion (𝓞 K) K w) n
      (restrictRootsOfUnity (algebraMap K w.Completion) n ζ)) : ℂ) =
        expCircle (infiniteInvAt K w b)) (u : rootsOfUnity n w.Completion) :
    ω (restrictRootsOfUnity (AdeleRing.ofCompletion (𝓞 K) K w) n u) = 1 :=
  apply_eq_one_of_isPrimitiveRoot (hζ.map_of_injective
    (restrictRootsOfUnity_injective (algebraMap K w.Completion) n
      (algebraMap K w.Completion).injective))
    (ω.toMonoidHom.comp (restrictRootsOfUnity (AdeleRing.ofCompletion (𝓞 K) K w) n))
    (hω.trans <| by
      rw [infiniteInvAt_eq_zero_of_isComplex K w hw, AddChar.map_zero_eq_one]) u

end TauCeti.ClassFieldTheory
