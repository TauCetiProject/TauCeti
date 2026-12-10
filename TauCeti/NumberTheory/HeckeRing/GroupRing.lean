/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.InvariantsAction
public import TauCeti.RepresentationTheory.Level.Algebra

/-!
# Representatives of the Hecke ring in the group ring

Let `(K, Δ)` be a Hecke pair in a group `G` (`IsHeckeTriple Δ K K`) and `A` a commutative ring.
An element `a = ∑_b c_b b` of the group ring `A[G]` acts on every representation of `G`; its
**coset function** is `a ⋆ 1_K = ∑_b c_b 1_{bK}`, the function
`Finsupp.mapDomain QuotientGroup.mk a.coeff` on `G ⧸ K`. On a `K`-fixed vector `v`,
`ρ(a) v = ∑_{gK} (a ⋆ 1_K)(gK) ρ(g) v` depends only on the coset function
(`Representation.asAlgebraHom_apply_eq_heckeOperator`), and `a` maps `K`-fixed vectors to
`K`-fixed vectors in every representation if and only if its coset function is left `K`-invariant
(`Subgroup.mem_universalLevelAlgebra_toSubmonoid_iff_mapDomain`).

* The elements with this property and supported on `Δ` form a subalgebra `𝔄(Δ, K)` of `A[G]`
  (`Submonoid.heckeRepresentatives`). Reading the coset function of such an `a` on the double
  cosets `K g K ⊆ Δ` gives an element of the Hecke ring `𝕋 Δ K A`
  (`Submonoid.cosetFunctionHom_apply_mk`), and this is a surjective `A`-algebra homomorphism
  `𝔄(Δ, K) →ₐ[A] 𝕋 Δ K A` (`Submonoid.cosetFunctionHom`, `Submonoid.cosetFunctionHom_surjective`)
  whose kernel consists of the `a` with coset function `0`
  (`Submonoid.cosetFunctionHom_eq_zero_iff`). On `K`-fixed vectors, `a` acts as its image
  (`Submonoid.coe_invariantsAction_cosetFunctionHom_apply`).

So an element of `𝔄(Δ, K)` is an element of the Hecke ring written as a combination of elements of
`Δ`, and two elements with the same coset function have the same image. Multiplicativity is
proved through the faithful action of `𝕋 Δ K A` on the `K`-fixed vectors of the permutation
representation on `A[G ⧸ K]`: the basis vector of the coset `K` is sent to the coset function
(`HeckeCosetModule.coeff_invariantsAction_invariantsSingleOne`).

## Main definitions

* `Submonoid.heckeRepresentatives Δ K A`: the subalgebra `𝔄(Δ, K)` of `A[G]`.
* `Submonoid.cosetFunctionHom Δ K A`: the `A`-algebra homomorphism `𝔄(Δ, K) →ₐ[A] 𝕋 Δ K A`
  reading `a ⋆ 1_K` on the double cosets.
* `HeckeCosetModule.toMonoidAlgebra f`: a representative of `f ∈ 𝕋 Δ K A` in `𝔄(Δ, K)`, the
  combination `∑_D f(D) ∑ᵢ bᵢ` over decompositions `D = ⊔ᵢ bᵢ K`.

## Main results

* `Submonoid.cosetFunctionHom_apply_mk`: the image of `a` takes the value `(a ⋆ 1_K)(g K)` at
  `K g K`.
* `Submonoid.coe_invariantsAction_cosetFunctionHom_apply`: on `K`-fixed vectors, `a` acts as its
  image in `𝕋 Δ K A`.
* `Submonoid.cosetFunctionHom_toMonoidAlgebra`, `Submonoid.cosetFunctionHom_surjective`,
  `Submonoid.cosetFunctionHom_eq_zero_iff`: `HeckeCosetModule.toMonoidAlgebra` is a section, so
  the homomorphism is onto, with kernel the elements of coset function `0`.
* `Submonoid.cosetFunctionHom_eq_of_mapDomain_eq`: elements with the same coset function have the
  same image.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.1.

## Attribution

The subalgebra `𝔄(Δ, K)` is the generalisation to any Hecke pair of `New.Variety.heckeAlgebra`
(`src/Lib/Shimura/HeckeTower/HeckeData.lean`), the elements of the group ring supported on `GU⁺`
that preserve the `K(𝔑)`-fixed vectors; the coset function `a ⋆ 1_K` is the coset projection
`New.Variety.cosetFn` of the same file, and the action through cosets is `New.heckeFun`
(`src/Lib/Adelic/Hecke/Basic.lean`), in the Riemann Hypothesis project of the Lean community
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
`bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean). That project
does not compare these elements with the double-coset ring; the comparison is new here.
-/

public section
noncomputable section

open DoubleCoset Representation HeckeCosetModule

open scoped HeckeCosetModule

variable {G : Type*} [Group G]

/-! ### The subalgebra `𝔄(Δ, K)` -/

namespace Submonoid

section CommSemiring

variable (Δ : Submonoid G) (K : Subgroup G) (A : Type*) [CommSemiring A]

/-- **The representatives `𝔄(Δ, K)` of the Hecke ring in the group ring**: the elements of `A[G]`
supported on `Δ` that map the `K`-fixed vectors to `K`-fixed vectors in every representation of
`G` over `A`. -/
def heckeRepresentatives : Subalgebra A (MonoidAlgebra A G) :=
  K.toSubmonoid.universalLevelAlgebra A ⊓ Algebra.adjoin A (MonoidAlgebra.of A G '' (Δ : Set G))

variable {Δ K A}

/-- Membership in `𝔄(Δ, K)`: preserving `K`-fixed vectors in every representation, and being
supported on `Δ`. -/
theorem mem_heckeRepresentatives {a : MonoidAlgebra A G} :
    a ∈ Δ.heckeRepresentatives K A ↔
      a ∈ K.toSubmonoid.universalLevelAlgebra A ∧ ↑a.coeff.support ⊆ (Δ : Set G) := by
  rw [heckeRepresentatives, Algebra.mem_inf]
  refine and_congr_right' ?_
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← Submonoid.coe_map,
    Submonoid.closure_eq, Submonoid.coe_map]
  simp [MonoidAlgebra.of, ← MonoidAlgebra.supported_eq_span_single, MonoidAlgebra.mem_supported]

end CommSemiring

end Submonoid

/-! ### A representative of each element of the Hecke ring -/

namespace HeckeCosetModule

variable {Δ : Submonoid G} {K : Subgroup G} {A : Type*}

/-- **A representative of an element of the Hecke ring in the group ring**: the combination
`∑_D f(D) ∑ᵢ bᵢ`, where `D = ⊔ᵢ bᵢ K` is the decomposition of `D` along the chosen
representatives `bᵢ` of `K ⧸ (K ∩ g K g⁻¹)` times the representative `g` of `D`. -/
def toMonoidAlgebra [Semiring A] [IsHeckeTriple Δ K K] (f : 𝕋 Δ K A) : MonoidAlgebra A G :=
  Finsupp.linearCombination A (fun D : HeckeCoset Δ K K ↦
    ∑ i : DecompQuotient K K (D.rep : G), MonoidAlgebra.single ((i.out : G) * D.rep) (1 : A)) f

private theorem toMonoidAlgebra_eq_sum [Semiring A] [IsHeckeTriple Δ K K] (f : 𝕋 Δ K A) :
    f.toMonoidAlgebra = ∑ D ∈ f.support, f D •
      ∑ i : DecompQuotient K K (D.rep : G), MonoidAlgebra.single ((i.out : G) * D.rep) (1 : A) :=
  Finsupp.linearCombination_apply A f

variable [CommRing A] [IsHeckeTriple Δ K K]

/-- On `K`-fixed vectors, the representative `HeckeCosetModule.toMonoidAlgebra f` acts as `f`. -/
theorem asAlgebraHom_toMonoidAlgebra_apply (f : 𝕋 Δ K A) {V : Type*} [AddCommGroup V]
    [Module A V] (ρ : Representation A G V) (v : invariants (ρ.comp K.subtype)) :
    ρ.asAlgebraHom f.toMonoidAlgebra v = invariantsAction ρ f v := by
  conv_rhs => rw [eq_sum_smul_single f]
  rw [toMonoidAlgebra_eq_sum, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply,
    Submodule.coe_sum]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul,
    coe_invariantsAction_single_apply_eq_sum_of_isCosetSystem _ _
      (Subgroup.isCosetSystem_out_mul K K _), map_sum, LinearMap.sum_apply]
  simp only [asAlgebraHom_single, one_smul]

/-- The representative `HeckeCosetModule.toMonoidAlgebra f` lies in `𝔄(Δ, K)`. -/
theorem toMonoidAlgebra_mem_heckeRepresentatives (f : 𝕋 Δ K A) :
    f.toMonoidAlgebra ∈ Δ.heckeRepresentatives K A := by
  refine Submonoid.mem_heckeRepresentatives.mpr
    ⟨Subgroup.mem_universalLevelAlgebra_toSubmonoid_iff.mpr ?_, ?_⟩
  · rw [← coe_invariantsSingleOne A K, asAlgebraHom_toMonoidAlgebra_apply]
    simp
  · rw [toMonoidAlgebra_eq_sum]
    refine (MonoidAlgebra.mem_supported (R := A)).mp (Submodule.sum_mem _ fun D _ ↦
      Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
        (MonoidAlgebra.mem_supported (R := A)).mpr ?_))
    rw [MonoidAlgebra.coeff_single]
    exact (Finsupp.mem_supported A _).mp (Finsupp.single_mem_supported A (1 : A)
      (IsHeckeTriple.mem_of_mem_doubleCoset D.rep.property
        ((Subgroup.isCosetSystem_out_mul K K (D.rep : G)).mem_doubleCoset i)))

end HeckeCosetModule

/-! ### The homomorphism to the Hecke ring -/

namespace Submonoid

variable {Δ : Submonoid G} {K : Subgroup G} {A : Type*}

/-- Distinct double cosets have representatives in distinct left cosets. -/
private theorem rep_coe_injective :
    Function.Injective fun D : HeckeCoset Δ K K ↦ ((D.rep : G) : G ⧸ K) := fun D D' h ↦
  HeckeCoset.eq_of_mem_doubleCoset_rep (mem_doubleCoset_self K K (D.rep : G))
    (mem_doubleCoset_of_quotient_eq K.one_mem (by rw [_root_.one_mul]; exact h))

variable (Δ K A) in
/-- The element of the Hecke ring whose value at a double coset `D ⊆ Δ` is the value of the coset
function `a ⋆ 1_K` at the coset of the representative of `D`. For `a ∈ 𝔄(Δ, K)` the coset
function is constant on `D`; in general the value depends on the chosen representative. -/
private def heckeRingOfMonoidAlgebra [Semiring A] : MonoidAlgebra A G →ₗ[A] 𝕋 Δ K A :=
  Finsupp.lcomapDomain _ rep_coe_injective ∘ₗ
    Finsupp.lmapDomain A A (QuotientGroup.mk : G → G ⧸ K) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv A).toLinearMap

private theorem heckeRingOfMonoidAlgebra_apply [Semiring A] (a : MonoidAlgebra A G)
    (D : HeckeCoset Δ K K) :
    heckeRingOfMonoidAlgebra Δ K A a D =
      Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff ((D.rep : G) : G ⧸ K) :=
  (rfl)

/-- For `a ∈ 𝔄(Δ, K)`, the function `∑_D f(D) 1_D` on `G` of its image `f` in the Hecke ring is
its coset function `g ↦ (a ⋆ 1_K)(g K)`. -/
private theorem sum_mul_indicator_heckeRingOfMonoidAlgebra_apply [CommSemiring A]
    (hK : K.toSubmonoid ≤ Δ) {a : MonoidAlgebra A G} (ha : a ∈ Δ.heckeRepresentatives K A)
    (x : G) :
    ∑ D ∈ (heckeRingOfMonoidAlgebra Δ K A a).support,
        heckeRingOfMonoidAlgebra Δ K A a D * (doubleCoset (D.rep : G) K K).indicator 1 x =
      Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff (x : G ⧸ K) := by
  classical
  obtain ⟨ha₁, ha₂⟩ := mem_heckeRepresentatives.mp ha
  by_cases hx : x ∈ Δ
  · rw [sum_mul_indicator_doubleCoset_apply_of_mem _ (HeckeCoset.mem_doubleCoset_rep_mk ⟨x, hx⟩),
      heckeRingOfMonoidAlgebra_apply]
    obtain ⟨k, hk, k', hk', hrep⟩ :=
      mem_doubleCoset.mp (HeckeCoset.rep_mk_mem_doubleCoset (H₁ := K) (H₂ := K) ⟨x, hx⟩)
    rw [hrep, QuotientGroup.mk_mul_of_mem _ hk',
      Subgroup.mem_universalLevelAlgebra_toSubmonoid_iff_mapDomain.mp ha₁ k hk]
  · rw [sum_mul_indicator_doubleCoset_apply_of_notMem hK hK _ hx, eq_comm,
      ← Finsupp.notMem_support_iff]
    intro hq
    obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hq)
    obtain ⟨k, hk, k', hk', rfl⟩ := mem_doubleCoset.mp
      (mem_doubleCoset_of_quotient_eq K.one_mem (by rw [_root_.one_mul, hbx]) :
        x ∈ doubleCoset b (K : Set G) K)
    exact hx (Δ.mul_mem (Δ.mul_mem (hK hk) (ha₂ hb)) (hK hk'))

variable [CommRing A] [IsHeckeTriple Δ K K]

/-- For `a ∈ 𝔄(Δ, K)`, `a` acts on `K`-fixed vectors as its image in the Hecke ring. -/
private theorem coe_invariantsAction_heckeRingOfMonoidAlgebra_apply {V : Type*} [AddCommGroup V]
    [Module A V] (ρ : Representation A G V) {a : MonoidAlgebra A G}
    (ha : a ∈ Δ.heckeRepresentatives K A) (v : invariants (ρ.comp K.subtype)) :
    (invariantsAction ρ (heckeRingOfMonoidAlgebra Δ K A a) v : V) = ρ.asAlgebraHom a v := by
  rw [coe_invariantsAction_apply, asAlgebraHom_apply_eq_heckeOperator ρ K a ⟨v, by simp⟩]
  simp only [sum_mul_indicator_heckeRingOfMonoidAlgebra_apply
    (fun _ hk ↦ IsHeckeTriple.mem_of_mem_left K hk) ha]

/-- An element of `A[G]` whose action on the basis vector of the coset `K` in `A[G ⧸ K]` agrees
with that of an element `f` of the Hecke ring has image `f`. -/
private theorem heckeRingOfMonoidAlgebra_eq_of_asAlgebraHom_eq {a : MonoidAlgebra A G}
    {f : 𝕋 Δ K A}
    (h : (ofMulAction A G (G ⧸ K)).asAlgebraHom a (MonoidAlgebra.single ((1 : G) : G ⧸ K) 1) =
      (invariantsAction (ofMulAction A G (G ⧸ K)) f (invariantsSingleOne A K) :
        MonoidAlgebra A (G ⧸ K))) :
    heckeRingOfMonoidAlgebra Δ K A a = f := by
  ext D
  have hout : ((((D.rep : G) : G ⧸ K)).out : G) ∈ doubleCoset (D.rep : G) K K :=
    mem_doubleCoset_of_quotient_eq K.one_mem (by rw [_root_.one_mul, QuotientGroup.out_eq'])
  rw [heckeRingOfMonoidAlgebra_apply, ← MonoidAlgebra.coeff_asAlgebraHom_ofMulAction_single_one,
    h, coeff_invariantsAction_invariantsSingleOne,
    sum_mul_indicator_doubleCoset_apply_of_mem _ hout]

variable (Δ K A) in
/-- **The representatives `𝔄(Δ, K)` map onto the Hecke ring.** The `A`-algebra homomorphism
`𝔄(Δ, K) → 𝕋 Δ K A` reading the coset function `a ⋆ 1_K` of `a` on the double cosets
`K g K ⊆ Δ`. -/
def cosetFunctionHom : Δ.heckeRepresentatives K A →ₐ[A] 𝕋 Δ K A :=
  AlgHom.ofLinearMap
    (heckeRingOfMonoidAlgebra Δ K A ∘ₗ (Δ.heckeRepresentatives K A).val.toLinearMap)
    (heckeRingOfMonoidAlgebra_eq_of_asAlgebraHom_eq (by simp))
    fun a b ↦ heckeRingOfMonoidAlgebra_eq_of_asAlgebraHom_eq (by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val,
        map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply,
        ← coe_invariantsSingleOne A K,
        ← coe_invariantsAction_heckeRingOfMonoidAlgebra_apply _ b.property,
        ← coe_invariantsAction_heckeRingOfMonoidAlgebra_apply _ a.property])

/-- **The image of `a ∈ 𝔄(Δ, K)` in the Hecke ring** takes the value `(a ⋆ 1_K)(g K)` of the coset
function at the double coset `K g K`. -/
@[simp]
theorem cosetFunctionHom_apply_mk (a : Δ.heckeRepresentatives K A) (g : Δ) :
    cosetFunctionHom Δ K A a (HeckeCoset.mk K K g) =
      Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) (a : MonoidAlgebra A G).coeff
        ((g : G) : G ⧸ K) :=
  (sum_mul_indicator_doubleCoset_apply_of_mem _ (HeckeCoset.mem_doubleCoset_rep_mk g)).symm.trans
    (sum_mul_indicator_heckeRingOfMonoidAlgebra_apply
      (fun _ hk ↦ IsHeckeTriple.mem_of_mem_left K hk) a.property g)

/-- **An element of `𝔄(Δ, K)` acts on `K`-fixed vectors as its image in the Hecke ring.** For
`a ∈ 𝔄(Δ, K)` and a `K`-fixed vector `v` of a representation `ρ` of `G`, `ρ(a) v` is the action
of `Submonoid.cosetFunctionHom Δ K A a` on `v`. -/
theorem coe_invariantsAction_cosetFunctionHom_apply {V : Type*} [AddCommGroup V] [Module A V]
    (ρ : Representation A G V) (a : Δ.heckeRepresentatives K A)
    (v : invariants (ρ.comp K.subtype)) :
    (invariantsAction ρ (cosetFunctionHom Δ K A a) v : V) = ρ.asAlgebraHom a v :=
  coe_invariantsAction_heckeRingOfMonoidAlgebra_apply ρ a.property v

/-- The representative `HeckeCosetModule.toMonoidAlgebra f` of `f` maps to `f` in the Hecke
ring. -/
@[simp]
theorem cosetFunctionHom_toMonoidAlgebra (f : 𝕋 Δ K A) :
    cosetFunctionHom Δ K A ⟨f.toMonoidAlgebra, f.toMonoidAlgebra_mem_heckeRepresentatives⟩ = f :=
  heckeRingOfMonoidAlgebra_eq_of_asAlgebraHom_eq (a := f.toMonoidAlgebra) (by
    rw [← coe_invariantsSingleOne A K, asAlgebraHom_toMonoidAlgebra_apply])

/-- Elements of `𝔄(Δ, K)` with the same coset function have the same image in the Hecke ring. -/
theorem cosetFunctionHom_eq_of_mapDomain_eq {a b : Δ.heckeRepresentatives K A}
    (h : Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) (a : MonoidAlgebra A G).coeff =
      Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) (b : MonoidAlgebra A G).coeff) :
    cosetFunctionHom Δ K A a = cosetFunctionHom Δ K A b :=
  HeckeCosetModule.ext fun D ↦ by
    rw [← HeckeCoset.mk_rep D, cosetFunctionHom_apply_mk, cosetFunctionHom_apply_mk, h]

/-- **The kernel of `𝔄(Δ, K) → 𝕋 Δ K A`.** An element of `𝔄(Δ, K)` maps to `0` in the Hecke ring
if and only if its coset function `a ⋆ 1_K` is `0`. -/
theorem cosetFunctionHom_eq_zero_iff (a : Δ.heckeRepresentatives K A) :
    cosetFunctionHom Δ K A a = 0 ↔
      Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) (a : MonoidAlgebra A G).coeff = 0 := by
  rw [← MonoidAlgebra.coeff_asAlgebraHom_ofMulAction_single_one, ← coe_invariantsSingleOne A K,
    ← coe_invariantsAction_cosetFunctionHom_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ eq_of_invariantsAction_invariantsSingleOne_eq
    (Subtype.ext (MonoidAlgebra.ext_iff.mpr ?_))⟩
  · rw [h, map_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero, MonoidAlgebra.coeff_zero]
  · rw [h, map_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero, MonoidAlgebra.coeff_zero]

variable (Δ K A) in
/-- **Every element of the Hecke ring is the image of an element of `𝔄(Δ, K)`.** -/
theorem cosetFunctionHom_surjective : Function.Surjective (cosetFunctionHom Δ K A) := fun f ↦
  ⟨_, cosetFunctionHom_toMonoidAlgebra f⟩

end Submonoid
