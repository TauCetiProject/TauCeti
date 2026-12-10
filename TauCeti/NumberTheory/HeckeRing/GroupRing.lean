/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.InvariantsAction
public import TauCeti.RepresentationTheory.Level.Algebra
import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
import TauCeti.RepresentationTheory.HeckeOperator.Retraction

/-!
# Representatives of the Hecke ring in the group ring

Let `(K, Δ)` be a Hecke pair in a group `G` (`IsHeckeTriple Δ K K`) and `A` a commutative ring.
An element `a = ∑_b c_b b` of the group ring `A[G]` acts on every representation of `G`; its
**coset function** is `a ⋆ 1_K = ∑_b c_b 1_{bK}`, the function
`Finsupp.mapDomain QuotientGroup.mk a.coeff` on `G ⧸ K`. On a `K`-fixed vector `v`,
`ρ(a) v = ∑_{gK} (a ⋆ 1_K)(gK) ρ(g) v` depends only on the coset function
(`Representation.asAlgebraHom_apply_eq_heckeOperator`).

* `a` maps `K`-fixed vectors to `K`-fixed vectors in every representation of `G` over `A`
  (`a ∈ K.toSubmonoid.universalLevelAlgebra A`) if and only if its coset function is left
  `K`-invariant (`HeckeCosetModule.mem_universalLevelAlgebra_iff`).
* The elements with both properties and supported on `Δ` form a subalgebra `𝔄(Δ, K)` of `A[G]`
  (`HeckeCosetModule.heckeRepresentatives`). Reading the coset function of such an `a` on the
  double cosets `K g K ⊆ Δ` gives an element of the Hecke ring `𝕋 Δ K A`, and this is a
  surjective `A`-algebra homomorphism `𝔄(Δ, K) →ₐ[A] 𝕋 Δ K A`
  (`HeckeCosetModule.cosetFunctionHom`, `HeckeCosetModule.cosetFunctionHom_surjective`) whose
  kernel consists of the `a` with coset function `0`
  (`HeckeCosetModule.cosetFunctionHom_eq_zero_iff`). On `K`-fixed vectors, `a` acts as its image
  (`HeckeCosetModule.coe_invariantsAction_cosetFunctionHom_apply`).

So an element of `𝔄(Δ, K)` is an element of the Hecke ring written as a combination of elements of
`Δ`, and two elements with the same coset function have the same image. Multiplicativity is
proved through the faithful action of `𝕋 Δ K A` on the `K`-fixed vectors of the permutation
representation on `A[G ⧸ K]`: the basis vector of the coset `K` is sent to the coset function
(`HeckeCosetModule.coeff_invariantsAction_ofMulAction_single_one`).

## Main definitions

* `HeckeCosetModule.heckeRepresentatives Δ K A`: the subalgebra `𝔄(Δ, K)` of `A[G]`.
* `HeckeCosetModule.ofCosetFunction Δ K a`: the element `D ↦ (a ⋆ 1_K)(D.rep K)` of `𝕋 Δ K A`.
* `HeckeCosetModule.cosetFunctionHom Δ K A`: the same map on `𝔄(Δ, K)`, as an `A`-algebra
  homomorphism.
* `HeckeCosetModule.toMonoidAlgebra f`: a representative of `f ∈ 𝕋 Δ K A` in `𝔄(Δ, K)`, the
  combination `∑_D f(D) ∑ᵢ bᵢ` over decompositions `D = ⊔ᵢ bᵢ K`.

## Main results

* `HeckeCosetModule.mem_universalLevelAlgebra_iff`: `a` preserves `K`-fixed vectors in every
  representation if and only if its coset function is left `K`-invariant.
* `HeckeCosetModule.coe_invariantsAction_cosetFunctionHom_apply`: on `K`-fixed vectors, `a` acts
  as its image in `𝕋 Δ K A`.
* `HeckeCosetModule.cosetFunctionHom_surjective`, `HeckeCosetModule.cosetFunctionHom_eq_zero_iff`:
  the homomorphism is onto, with kernel the elements of coset function `0`.
* `HeckeCosetModule.ofCosetFunction_congr`: elements with the same coset function have the same
  image.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.1.

## Attribution

The subalgebra `𝔄(Δ, K)` is the generalisation to any Hecke pair of `New.Variety.heckeAlgebra`
(`src/Lib/Shimura/HeckeTower/HeckeData.lean`), the elements of the group ring supported on `GU⁺`
that preserve the `K(𝔑)`-fixed vectors, and the action through cosets is `New.heckeFun`
(`src/Lib/Adelic/Hecke/Basic.lean`), in the Riemann Hypothesis project of the Lean community
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
`bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean). That project
does not compare these elements with the double-coset ring; the comparison is new here.
-/

public section
noncomputable section

open DoubleCoset Representation

open scoped HeckeCosetModule

namespace HeckeCosetModule

variable {G : Type*} [Group G] {Δ : Submonoid G} {K : Subgroup G} {A : Type*} [CommRing A]

/-! ### The coset function and the level algebra -/

/-- On the permutation representation of `G` on `A[G ⧸ K]`, `a ∈ A[G]` sends the basis vector of
the coset `K` to its coset function `∑_b c_b [bK]`. -/
theorem coeff_asAlgebraHom_ofMulAction_single_one (a : MonoidAlgebra A G) :
    ((ofMulAction A G (G ⧸ K)).asAlgebraHom a (MonoidAlgebra.single ((1 : G) : G ⧸ K) 1)).coeff =
      Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, Finsupp.mapDomain_add]
  | single g c => simp [asAlgebraHom_single, Finsupp.mapDomain_single,
      MulAction.Quotient.smul_mk]

/-- **Preserving fixed vectors, through the coset function.** An element `a ∈ A[G]` maps the
`K`-fixed vectors to `K`-fixed vectors in every representation of `G` over `A` if and only if its
coset function `a ⋆ 1_K` is left `K`-invariant. -/
theorem mem_universalLevelAlgebra_iff {a : MonoidAlgebra A G} :
    a ∈ K.toSubmonoid.universalLevelAlgebra A ↔ ∀ k ∈ K, ∀ g : G,
      Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff ((k * g : G) : G ⧸ K) =
        Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff (g : G ⧸ K) := by
  rw [Subgroup.mem_universalLevelAlgebra_toSubmonoid_iff,
    mem_weightSpace_comp_subgroup_subtype_one_iff]
  simp only [MonoidAlgebra.ext_iff, Finsupp.ext_iff, coeff_ofMulAction,
    coeff_asAlgebraHom_ofMulAction_single_one]
  refine ⟨fun h k hk g ↦ ?_, fun h k hk q ↦ ?_⟩
  · simpa [MulAction.Quotient.smul_mk] using h k⁻¹ (K.inv_mem hk) g
  · induction q using QuotientGroup.induction_on with
    | H g => simpa [MulAction.Quotient.smul_mk] using h k⁻¹ (K.inv_mem hk) g

variable (Δ K A)

/-- **The representatives `𝔄(Δ, K)` of the Hecke ring in the group ring**: the elements of `A[G]`
supported on `Δ` that map the `K`-fixed vectors to `K`-fixed vectors in every representation of
`G` over `A`. -/
def heckeRepresentatives : Subalgebra A (MonoidAlgebra A G) where
  carrier := {a | a ∈ K.toSubmonoid.universalLevelAlgebra A ∧ ↑a.coeff.support ⊆ (Δ : Set G)}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, fun g hg ↦ by
    classical
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset a b hg)
    exact Δ.mul_mem (ha.2 hx) (hb.2 hy)⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, fun g hg ↦ by
    classical
    rcases Finset.mem_union.mp
      (Finsupp.support_add (by simpa [MonoidAlgebra.coeff_add] using hg)) with hg | hg
    exacts [ha.2 hg, hb.2 hg]⟩
  algebraMap_mem' c := ⟨Subalgebra.algebraMap_mem _ c, fun g hg ↦ by
    obtain rfl : g = 1 := by
      simpa [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.coeff_single] using
        Finsupp.support_single_subset hg
    exact Δ.one_mem⟩

variable {Δ K A}

/-- Membership in `𝔄(Δ, K)`: preserving `K`-fixed vectors in every representation, and being
supported on `Δ`. -/
theorem mem_heckeRepresentatives {a : MonoidAlgebra A G} :
    a ∈ heckeRepresentatives Δ K A ↔
      a ∈ K.toSubmonoid.universalLevelAlgebra A ∧ ↑a.coeff.support ⊆ (Δ : Set G) :=
  Iff.rfl

/-! ### The Hecke ring as functions on `G` -/

/-- An element `f` of the Hecke ring, read as the function `∑_D f(D) 1_D` on `G`, takes the
value `f(D)` on each double coset `D`. -/
theorem sum_mul_indicator_doubleCoset_apply_of_mem (f : 𝕋 Δ K A) {D : HeckeCoset Δ K K} {x : G}
    (hx : x ∈ doubleCoset (D.rep : G) K K) :
    ∑ D' ∈ f.support, f D' * (doubleCoset (D'.rep : G) K K).indicator 1 x = f D := by
  rw [Finset.sum_eq_single D
      (fun D' _ hD' ↦ by
        rw [Set.indicator_of_notMem fun hx' ↦ hD' (HeckeCoset.toSet_injective (by
            rw [HeckeCoset.toSet_eq_doubleCoset_rep, HeckeCoset.toSet_eq_doubleCoset_rep,
              ← doubleCoset_eq_of_mem hx', doubleCoset_eq_of_mem hx])),
          MulZeroClass.mul_zero])
      (fun hD ↦ by rw [notMem_support_iff.mp hD, MulZeroClass.zero_mul]),
    Set.indicator_of_mem hx, Pi.one_apply, MulOneClass.mul_one]

variable [IsHeckeTriple Δ K K]

/-- An element `f` of the Hecke ring, read as the function `∑_D f(D) 1_D` on `G`, vanishes
outside `Δ`. -/
theorem sum_mul_indicator_doubleCoset_apply_of_notMem (f : 𝕋 Δ K A) {x : G} (hx : x ∉ Δ) :
    ∑ D ∈ f.support, f D * (doubleCoset (D.rep : G) K K).indicator 1 x = 0 :=
  Finset.sum_eq_zero fun D _ ↦ by
    rw [Set.indicator_of_notMem fun h ↦ hx (IsHeckeTriple.mem_of_mem_doubleCoset D.rep.property h),
      MulZeroClass.mul_zero]

/-- An element `f` of the Hecke ring, read as the function `∑_D f(D) 1_D` on `G`, is supported on
finitely many cosets `x K`. -/
theorem finite_sum_mul_indicator_doubleCoset (f : 𝕋 Δ K A) :
    {q : G ⧸ K |
      ∑ D ∈ f.support, f D * (doubleCoset (D.rep : G) K K).indicator 1 (q.out : G) ≠ 0}.Finite :=
  (f.support.finite_toSet.biUnion fun D _ ↦
    (Subgroup.isCosetSystem_out_mul K K (D.rep : G)).finite_support_indicator (1 : G → A)).subset
    fun _ hq ↦ by
      obtain ⟨D, hD, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      exact Set.mem_biUnion hD (right_ne_zero_of_mul h)

variable (K A) in
/-- The basis vector of the coset `K` is a `K`-fixed vector of `A[G ⧸ K]`. -/
theorem exists_coe_eq_single_one :
    ∃ v : invariants ((ofMulAction A G (G ⧸ K)).comp K.subtype),
      (v : MonoidAlgebra A (G ⧸ K)) = MonoidAlgebra.single ((1 : G) : G ⧸ K) 1 :=
  ⟨⟨_, by simpa using single_one_mem_weightSpace_ofMulAction A K⟩, rfl⟩

/-- **The Hecke ring acting on the basis vector of `K`.** On the permutation representation of `G`
on `A[G ⧸ K]`, an element `f` of the Hecke ring sends the basis vector of the coset `K` to the
element whose coefficient at `q` is the value of `∑_D f(D) 1_D` at a representative of `q`. -/
theorem coeff_invariantsAction_ofMulAction_single_one (f : 𝕋 Δ K A)
    {v : invariants ((ofMulAction A G (G ⧸ K)).comp K.subtype)}
    (hv : (v : MonoidAlgebra A (G ⧸ K)) = MonoidAlgebra.single ((1 : G) : G ⧸ K) 1) (q : G ⧸ K) :
    (invariantsAction (ofMulAction A G (G ⧸ K)) f v : MonoidAlgebra A (G ⧸ K)).coeff q =
      ∑ D ∈ f.support, f D * (doubleCoset (D.rep : G) K K).indicator 1 (q.out : G) := by
  rw [coe_invariantsAction_apply,
    heckeOperator_apply_eq_heckeOp _ (finite_sum_mul_indicator_doubleCoset f), hv,
    coeff_heckeOp_ofMulAction_single_mk_one (finite_sum_mul_indicator_doubleCoset f)]

/-- **The Hecke ring acts faithfully on the basis vector of `K`.** Two elements of the Hecke ring
that send the basis vector of the coset `K` in `A[G ⧸ K]` to the same vector are equal. -/
theorem eq_of_invariantsAction_ofMulAction_eq {f f' : 𝕋 Δ K A}
    {v : invariants ((ofMulAction A G (G ⧸ K)).comp K.subtype)}
    (hv : (v : MonoidAlgebra A (G ⧸ K)) = MonoidAlgebra.single ((1 : G) : G ⧸ K) 1)
    (h : invariantsAction (ofMulAction A G (G ⧸ K)) f v =
      invariantsAction (ofMulAction A G (G ⧸ K)) f' v) : f = f' := by
  ext D
  have hout : ((((D.rep : G) : G ⧸ K)).out : G) ∈ doubleCoset (D.rep : G) K K :=
    mem_doubleCoset_of_quotient_eq K.one_mem (by rw [MulOneClass.one_mul, QuotientGroup.out_eq'])
  simpa only [coeff_invariantsAction_ofMulAction_single_one _ hv,
    sum_mul_indicator_doubleCoset_apply_of_mem _ hout] using
    congrArg (fun w : invariants ((ofMulAction A G (G ⧸ K)).comp K.subtype) ↦
      (w : MonoidAlgebra A (G ⧸ K)).coeff ((D.rep : G) : G ⧸ K)) h

/-! ### The homomorphism to the Hecke ring -/

open Classical in
variable (Δ K) in
/-- The element of the Hecke ring whose value at a double coset `D ⊆ Δ` is the value of the coset
function `a ⋆ 1_K` at the coset of the representative of `D`. For `a ∈ 𝔄(Δ, K)` the coset
function is constant on `D`, and this reads `a ⋆ 1_K` on the double cosets. -/
def ofCosetFunction (a : MonoidAlgebra A G) : 𝕋 Δ K A :=
  of <| Finsupp.onFinset ((a.coeff.support.subtype (· ∈ Δ)).image (HeckeCoset.mk K K))
    (fun D ↦ Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff ((D.rep : G) : G ⧸ K))
    fun D hD ↦ by
      obtain ⟨b, hb, hbD⟩ :=
        Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hD))
      have hbmem : b ∈ doubleCoset (D.rep : G) K K :=
        mem_doubleCoset_of_quotient_eq K.one_mem (by rwa [MulOneClass.one_mul])
      exact Finset.mem_image.mpr ⟨⟨b, IsHeckeTriple.mem_of_mem_doubleCoset D.rep.property hbmem⟩,
        Finset.mem_subtype.mpr hb, HeckeCoset.mem_toSet_iff.mp
          (by rwa [HeckeCoset.toSet_eq_doubleCoset_rep])⟩

/-- The value of `HeckeCosetModule.ofCosetFunction` at a double coset `D`. -/
theorem ofCosetFunction_apply (a : MonoidAlgebra A G) (D : HeckeCoset Δ K K) :
    ofCosetFunction Δ K a D =
      Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff ((D.rep : G) : G ⧸ K) :=
  (rfl)

/-- For `a ∈ 𝔄(Δ, K)`, the function `∑_D f(D) 1_D` on `G` of its image `f` in the Hecke ring is
its coset function `g ↦ (a ⋆ 1_K)(g K)`. -/
theorem sum_mul_indicator_ofCosetFunction_apply {a : MonoidAlgebra A G}
    (ha : a ∈ heckeRepresentatives Δ K A) (x : G) :
    ∑ D ∈ (ofCosetFunction Δ K a).support,
        ofCosetFunction Δ K a D * (doubleCoset (D.rep : G) K K).indicator 1 x =
      Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff (x : G ⧸ K) := by
  classical
  by_cases hx : x ∈ Δ
  · rw [sum_mul_indicator_doubleCoset_apply_of_mem _ (HeckeCoset.mem_doubleCoset_rep_mk ⟨x, hx⟩),
      ofCosetFunction_apply]
    obtain ⟨k, hk, k', hk', hrep⟩ :=
      mem_doubleCoset.mp (HeckeCoset.rep_mk_mem_doubleCoset (H₁ := K) (H₂ := K) ⟨x, hx⟩)
    rw [hrep, QuotientGroup.mk_mul_of_mem _ hk', mem_universalLevelAlgebra_iff.mp ha.1 k hk]
  · rw [sum_mul_indicator_doubleCoset_apply_of_notMem _ hx, eq_comm, ← Finsupp.notMem_support_iff]
    intro hq
    obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hq)
    exact hx (IsHeckeTriple.mem_of_mem_doubleCoset (ha.2 hb)
      (mem_doubleCoset_of_quotient_eq K.one_mem (by rw [MulOneClass.one_mul, hbx])))

/-- **An element of `𝔄(Δ, K)` acts on `K`-fixed vectors as its image in the Hecke ring.** For
`a ∈ 𝔄(Δ, K)` and a `K`-fixed vector `v` of a representation `ρ` of `G`, `ρ(a) v` is the action
of `HeckeCosetModule.ofCosetFunction Δ K a` on `v`. -/
theorem coe_invariantsAction_ofCosetFunction_apply {V : Type*} [AddCommGroup V] [Module A V]
    (ρ : Representation A G V) {a : MonoidAlgebra A G} (ha : a ∈ heckeRepresentatives Δ K A)
    (v : invariants (ρ.comp K.subtype)) :
    (invariantsAction ρ (ofCosetFunction Δ K a) v : V) = ρ.asAlgebraHom a v := by
  rw [coe_invariantsAction_apply,
    asAlgebraHom_apply_eq_heckeOperator ρ K a ⟨v, by simp⟩]
  simp only [sum_mul_indicator_ofCosetFunction_apply ha]

/-- **A representative of an element of the Hecke ring in the group ring**: the combination
`∑_D f(D) ∑ᵢ bᵢ`, where `D = ⊔ᵢ bᵢ K` is the decomposition of `D` along the chosen
representatives `bᵢ` of `K ⧸ (K ∩ g K g⁻¹)` times the representative `g` of `D`. -/
def toMonoidAlgebra (f : 𝕋 Δ K A) : MonoidAlgebra A G :=
  ∑ D ∈ f.support, f D • ∑ i : DecompQuotient K K (D.rep : G),
    MonoidAlgebra.single ((i.out : G) * D.rep) (1 : A)

/-- On `K`-fixed vectors, the representative `HeckeCosetModule.toMonoidAlgebra f` acts as `f`. -/
theorem asAlgebraHom_toMonoidAlgebra_apply (f : 𝕋 Δ K A) {V : Type*} [AddCommGroup V] [Module A V]
    (ρ : Representation A G V) (v : invariants (ρ.comp K.subtype)) :
    ρ.asAlgebraHom (toMonoidAlgebra f) v = invariantsAction ρ f v := by
  rw [← AlgHom.toLinearMap_apply (invariantsAction ρ) f, toLinearMap_invariantsAction,
    invariantsActionLinearMap_apply, sum_def, LinearMap.sum_apply, Submodule.coe_sum,
    toMonoidAlgebra, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul,
    D.invariantsHecke_eq_sum_of_isCosetSystem ρ (Subgroup.isCosetSystem_out_mul K K (D.rep : G)),
    map_sum, LinearMap.sum_apply]
  simp only [asAlgebraHom_single, one_smul]

/-- The representative `HeckeCosetModule.toMonoidAlgebra f` lies in `𝔄(Δ, K)`. -/
theorem toMonoidAlgebra_mem_heckeRepresentatives (f : 𝕋 Δ K A) :
    toMonoidAlgebra f ∈ heckeRepresentatives Δ K A := by
  obtain ⟨v, hv⟩ := exists_coe_eq_single_one K A
  refine ⟨Subgroup.mem_universalLevelAlgebra_toSubmonoid_iff.mpr ?_, ?_⟩
  · rw [← hv, asAlgebraHom_toMonoidAlgebra_apply]
    simp
  · refine (MonoidAlgebra.mem_supported (R := A)).mp (Submodule.sum_mem _ fun D _ ↦
      Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_))
    refine (MonoidAlgebra.mem_supported (R := A)).mpr fun g hg ↦ ?_
    rw [MonoidAlgebra.coeff_single, Finset.mem_coe] at hg
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hg)]
    exact IsHeckeTriple.mem_of_mem_doubleCoset D.rep.property
      ((Subgroup.isCosetSystem_out_mul K K (D.rep : G)).mem_doubleCoset i)

/-- The image of the representative `HeckeCosetModule.toMonoidAlgebra f` in the Hecke ring is
`f`. -/
theorem ofCosetFunction_toMonoidAlgebra (f : 𝕋 Δ K A) :
    ofCosetFunction Δ K (toMonoidAlgebra f) = f := by
  obtain ⟨v, hv⟩ := exists_coe_eq_single_one K A
  exact eq_of_invariantsAction_ofMulAction_eq hv (Subtype.ext (by
    rw [coe_invariantsAction_ofCosetFunction_apply _ (toMonoidAlgebra_mem_heckeRepresentatives f),
      asAlgebraHom_toMonoidAlgebra_apply]))

/-- Elements of `A[G]` with the same coset function have the same image in the Hecke ring. -/
theorem ofCosetFunction_congr {a b : MonoidAlgebra A G}
    (h : Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff =
      Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) b.coeff) :
    ofCosetFunction Δ K a = ofCosetFunction Δ K b :=
  ext fun D ↦ by rw [ofCosetFunction_apply, ofCosetFunction_apply, h]

/-- An element of `A[G]` whose action on the basis vector of the coset `K` in `A[G ⧸ K]` agrees
with that of an element `f` of the Hecke ring has image `f`. -/
theorem ofCosetFunction_eq_of_asAlgebraHom_eq {a : MonoidAlgebra A G} {f : 𝕋 Δ K A}
    {v : invariants ((ofMulAction A G (G ⧸ K)).comp K.subtype)}
    (hv : (v : MonoidAlgebra A (G ⧸ K)) = MonoidAlgebra.single ((1 : G) : G ⧸ K) 1)
    (h : (ofMulAction A G (G ⧸ K)).asAlgebraHom a v =
      (invariantsAction (ofMulAction A G (G ⧸ K)) f v : MonoidAlgebra A (G ⧸ K))) :
    ofCosetFunction Δ K a = f := by
  rw [← ofCosetFunction_toMonoidAlgebra f]
  refine ofCosetFunction_congr ?_
  rw [← coeff_asAlgebraHom_ofMulAction_single_one, ← coeff_asAlgebraHom_ofMulAction_single_one,
    ← hv, h, asAlgebraHom_toMonoidAlgebra_apply]

variable (Δ K A) in
/-- **The representatives `𝔄(Δ, K)` map onto the Hecke ring.** The `A`-algebra homomorphism
`𝔄(Δ, K) → 𝕋 Δ K A` reading the coset function `a ⋆ 1_K` of `a` on the double cosets
`K g K ⊆ Δ`. -/
def cosetFunctionHom : heckeRepresentatives Δ K A →ₐ[A] 𝕋 Δ K A where
  toFun a := ofCosetFunction Δ K (a : MonoidAlgebra A G)
  map_one' := by
    obtain ⟨v, hv⟩ := exists_coe_eq_single_one K A
    exact ofCosetFunction_eq_of_asAlgebraHom_eq hv (by simp)
  map_mul' a b := by
    obtain ⟨v, hv⟩ := exists_coe_eq_single_one K A
    refine ofCosetFunction_eq_of_asAlgebraHom_eq hv ?_
    simp only [map_mul, Subalgebra.coe_mul, Module.End.mul_eq_comp, LinearMap.comp_apply,
      coe_invariantsAction_ofCosetFunction_apply _ a.property,
      coe_invariantsAction_ofCosetFunction_apply _ b.property]
  map_zero' := by
    obtain ⟨v, hv⟩ := exists_coe_eq_single_one K A
    exact ofCosetFunction_eq_of_asAlgebraHom_eq hv (by simp)
  map_add' a b := by
    obtain ⟨v, hv⟩ := exists_coe_eq_single_one K A
    refine ofCosetFunction_eq_of_asAlgebraHom_eq hv ?_
    simp only [map_add, Subalgebra.coe_add, LinearMap.add_apply, Submodule.coe_add,
      coe_invariantsAction_ofCosetFunction_apply _ a.property,
      coe_invariantsAction_ofCosetFunction_apply _ b.property]
  commutes' c := by
    obtain ⟨v, hv⟩ := exists_coe_eq_single_one K A
    exact ofCosetFunction_eq_of_asAlgebraHom_eq hv (by simp)

/-- `HeckeCosetModule.cosetFunctionHom` is `HeckeCosetModule.ofCosetFunction`. -/
@[simp]
theorem cosetFunctionHom_apply (a : heckeRepresentatives Δ K A) :
    cosetFunctionHom Δ K A a = ofCosetFunction Δ K (a : MonoidAlgebra A G) :=
  (rfl)

/-- **The kernel of `𝔄(Δ, K) → 𝕋 Δ K A`.** An element of `𝔄(Δ, K)` maps to `0` in the Hecke ring
if and only if its coset function `a ⋆ 1_K` is `0`. -/
theorem cosetFunctionHom_eq_zero_iff (a : heckeRepresentatives Δ K A) :
    cosetFunctionHom Δ K A a = 0 ↔
      Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) (a : MonoidAlgebra A G).coeff = 0 := by
  obtain ⟨v, hv⟩ := exists_coe_eq_single_one K A
  rw [← coeff_asAlgebraHom_ofMulAction_single_one, ← hv, cosetFunctionHom_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ofCosetFunction_eq_of_asAlgebraHom_eq hv ?_⟩
  · rw [← coe_invariantsAction_ofCosetFunction_apply _ a.property, h, map_zero,
      LinearMap.zero_apply, ZeroMemClass.coe_zero, MonoidAlgebra.coeff_zero]
  · rw [map_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero]
    exact MonoidAlgebra.ext_iff.mpr (by rw [h, MonoidAlgebra.coeff_zero])

variable (Δ K A) in
/-- **Every element of the Hecke ring is the image of an element of `𝔄(Δ, K)`.** -/
theorem cosetFunctionHom_surjective : Function.Surjective (cosetFunctionHom Δ K A) := fun f ↦
  ⟨⟨_, toMonoidAlgebra_mem_heckeRepresentatives f⟩, ofCosetFunction_toMonoidAlgebra f⟩

end HeckeCosetModule
