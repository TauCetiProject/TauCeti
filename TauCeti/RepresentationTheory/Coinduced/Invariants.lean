/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.LinearAlgebra.Dimension.Pi
import TauCeti.RepresentationTheory.EquivariantExtension
import TauCeti.RepresentationTheory.Stabilizer

/-!
# Invariants of coinduced representations

Let `H` and `K` be subgroups of a group `G` and `σ` a representation of `H` on an `A`-module `V`.
A `K`-invariant vector of the coinduced representation `σ.coind H.subtype` is a function
`f : G → V` with `f (h * g) = σ h (f g)` for `h ∈ H` and `f (g * k) = f g` for `k ∈ K`. Such a
function is determined by its values at representatives `x` of the double cosets `H x K`, and
the value at `x` is fixed by `H ∩ x K x⁻¹` (`TauCeti.mackeySubgroup x K H`): for `h = x k x⁻¹` in
it, `σ h (f x) = f (h * x) = f (x * k) = f x`. Conversely, every family of such fixed vectors
extends, by `Representation.cosetExtension`, to a `K`-invariant vector. So evaluation at the
representatives is an isomorphism

`(coind_H^G σ)^K ≃ ∏_{x ∈ H \ G / K} σ^{H ∩ x K x⁻¹}`

(`Representation.invariantsCoindEquiv`). No topology and no finiteness of the double coset space
is used. When `G = H K`, there is one double coset, and the isomorphism is evaluation at `1`,
`(coind_H^G σ)^K ≃ σ^{H ∩ K}` (`Representation.invariantsCoindEquivOfMulEqUniv`). When `σ` is
trivial on all the groups `H ∩ x K x⁻¹`, the invariants are the families of vectors of `V` indexed
by the double cosets (`Representation.invariantsCoindEquivFun`).

For the support modulo `H` (`Representation.coindSupport`) of a `K`-invariant function `f`, the
same decomposition shows that it is the union, over the double cosets `q` with `f (c q) ≠ 0`, of
the `K`-orbits of the cosets `(c q)⁻¹ H` in `G ⧸ H`, and that these orbits are pairwise disjoint.
This is what identifies the compactly supported ones when `G` is a topological group, in
`TauCeti.RepresentationTheory.Smooth.Induction.Invariants`.

## Main definitions

* `Representation.invariantsCoindEquiv σ hc`: for representatives `c q` of the double cosets
  `q ∈ H \ G / K` (`hc`), the isomorphism `(coind_H^G σ)^K ≃ ∏_q σ^{H ∩ c q K (c q)⁻¹}`,
  `f ↦ (q ↦ f (c q))`.
* `Representation.invariantsCoindEquivOfMulEqUniv σ hHK`: under `G = H K`, the isomorphism
  `(coind_H^G σ)^K ≃ σ^{H ∩ K}`, `f ↦ f 1`.
* `Representation.invariantsCoindEquivFun σ hx hσ`: for elements `x j` that represent each double
  coset once (`hx`), and `σ` trivial on the groups `H ∩ x j K (x j)⁻¹` (`hσ`), the isomorphism
  `(coind_H^G σ)^K ≃ (ι → V)`, `f ↦ (j ↦ f (x j))`.

## Main results

* `Representation.mem_invariants_coind_comp_subtype_iff`: a coinduced function is `K`-invariant
  exactly when it is right `K`-invariant as a function on `G`.
* `Representation.coindV_val_mul_mul_of_mem_invariants`: a `K`-invariant coinduced function takes
  the value `σ h (f x)` at `h * x * k`.
* `Representation.coindV_val_eq_of_mem_invariants`: the same value `σ h (f x)` at every point of
  the coset `h * x * K`.
* `Representation.coindV_val_mem_invariants_mackeySubgroup`: the value at `x` of a `K`-invariant
  coinduced function is fixed by `H ∩ x K x⁻¹`.
* `Representation.coe_invariantsCoindEquiv_apply`, `Representation.invariantsCoindEquiv_symm_apply`:
  the isomorphism is evaluation at the representatives, and its inverse sends a family `w` to the
  function `h * c q * k ↦ σ h (w q)`; in particular its value at `c q` is `w q`
  (`Representation.invariantsCoindEquiv_symm_apply_rep`).
* `Representation.coindV_eq_of_forall_val_eq`: two `K`-invariant coinduced functions that agree at
  the representatives are equal.
* `Representation.finrank_invariants_coind`: if `σ` is trivial on the groups `H ∩ x K x⁻¹`, the
  dimension of the `K`-invariants is the number of double cosets times the dimension of `σ`.
* `Representation.exists_mem_invariants_coind_forall_apply_eq`: for `K' ≤ K` normal in `K`, a
  family of vectors fixed by the groups `H ∩ c q K' (c q)⁻¹` extends to a `K'`-invariant coinduced
  function whose values are translates of the family.
* `Representation.coindSupport_eq_biUnion`: the support modulo `H` of a `K`-invariant coinduced
  function is the union of the `K`-orbits of `(c q)⁻¹ H` over the `q` with `f (c q) ≠ 0`.

The `K`-orbits of `(c q)⁻¹ H` for distinct `q` are disjoint by
`TauCeti.doubleCosetMk_eq_of_mk_inv_eq_mk_mul_inv`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, §2.4.
* J. Bernstein, *Second adjointness for representations of reductive p-adic groups*, 1987
  manuscript, §2.3 (vii).
-/

public section

open TauCeti Set
open scoped Pointwise

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V]
  {H : Subgroup G} (σ : Representation A H V) {K : Subgroup G}

/-- A coinduced function is `K`-invariant exactly when it is right `K`-invariant as a function. -/
theorem mem_invariants_coind_comp_subtype_iff {H' : Type*} [Group H'] (ρ : Representation A H' V)
    {φ : H' →* G} {f : coindV φ ρ} :
    f ∈ invariants ((coind φ ρ).comp K.subtype) ↔ ∀ g, ∀ k ∈ K, f.val (g * k) = f.val g := by
  refine mem_invariants_comp_subtype_iff.trans ⟨fun hf g k hk ↦ ?_, fun hf k hk ↦ ?_⟩
  · simpa [coe_coind_apply] using congrArg (fun f ↦ f.val g) (mem_stabilizer.1 (hf hk))
  · exact mem_stabilizer.2 (Subtype.ext (funext fun g ↦ by simpa using hf g k hk))

/-- The value of a `K`-invariant coinduced function at `h * x * k` (`h ∈ H`, `k ∈ K`) is
`σ h (f x)`. -/
theorem coindV_val_mul_mul_of_mem_invariants {f : σ.coindV H.subtype}
    (hf : f ∈ invariants ((σ.coind H.subtype).comp K.subtype)) (h : H) (x : G) {k : G}
    (hk : k ∈ K) : f.val (h * x * k) = σ h (f.val x) := by
  rw [σ.mem_invariants_coind_comp_subtype_iff.1 hf _ _ hk]
  simpa using f.property h x

/-- **The value of a `K`-invariant coinduced function at `x` is fixed by `H ∩ x K x⁻¹`.** For
`h = x k x⁻¹` in `H ∩ x K x⁻¹`, `σ h (f x) = f (h * x) = f (x * k) = f x`. -/
theorem coindV_val_mem_invariants_mackeySubgroup {f : σ.coindV H.subtype}
    (hf : f ∈ invariants ((σ.coind H.subtype).comp K.subtype)) (x : G) :
    f.val x ∈ invariants (σ.comp ((mackeySubgroup x K H).subgroupOf H).subtype) := by
  rw [mem_invariants]
  rintro ⟨h, hh⟩
  rw [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff] at hh
  have hx := (σ.mem_invariants_coind_comp_subtype_iff.1 hf) x _ hh.2
  rw [(by group : x * (x⁻¹ * h * x) = h * x)] at hx
  simpa [hx] using (f.property h x).symm

/-- A `K`-invariant coinduced function takes the value `σ h (f x)` at every point `g` of the coset
`h * x * K`. -/
theorem coindV_val_eq_of_mem_invariants {f : σ.coindV H.subtype}
    (hf : f ∈ invariants ((σ.coind H.subtype).comp K.subtype)) (h : H) (x : G) {g : G}
    (hg : ((h * x : G) : G ⧸ K) = g) : f.val g = σ h (f.val x) := by
  have hfg := σ.coindV_val_mul_mul_of_mem_invariants hf h x (QuotientGroup.eq.1 hg)
  rwa [mul_inv_cancel_left] at hfg

variable {c : DoubleCoset.Quotient (H : Set G) K → G}

/-- Values fixed by the groups `H ∩ c q K (c q)⁻¹` are compatible for extension along the
representatives `c`: if `(c q₁)⁻¹ * h * c q₂ ∈ K`, then `q₁ = q₂` and `h` fixes the value. -/
private theorem cosetCompatible_of_mem_invariants
    (hc : ∀ q, DoubleCoset.mk H K (c q) = q)
    (w : ∀ q, invariants (σ.comp ((mackeySubgroup (c q) K H).subgroupOf H).subtype)) :
    σ.CosetCompatible H.subtype c K fun q ↦ (w q : V) := by
  refine (σ.cosetCompatible_iff H.subtype c K _).2 fun h q₁ q₂ hk ↦ ?_
  -- The representatives lie in the same double coset, so they are equal.
  obtain rfl : q₁ = q₂ := by
    rw [← hc q₁, ← hc q₂, DoubleCoset.eq]
    exact ⟨h⁻¹, H.inv_mem h.property, (c q₁)⁻¹ * h * c q₂, hk, by group⟩
  have hh : h ∈ (mackeySubgroup (c q₁) K H).subgroupOf H := by
    rw [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff]
    exact ⟨h.property, hk⟩
  exact (mem_invariants _ _).1 (w q₁).property ⟨h, hh⟩

/-- The `K`-invariant coinduced function extending a family of values `w q` fixed by
`H ∩ c q K (c q)⁻¹`. -/
private noncomputable def invariantsCoindExtend (hc : ∀ q, DoubleCoset.mk H K (c q) = q)
    (w : ∀ q, invariants (σ.comp ((mackeySubgroup (c q) K H).subgroupOf H).subtype)) :
    invariants ((σ.coind H.subtype).comp K.subtype) :=
  ⟨⟨σ.cosetExtension H.subtype c K fun q ↦ (w q : V), mem_coindV.2 fun h g ↦
      σ.cosetExtension_mul_left H.subtype c K _ (σ.cosetCompatible_of_mem_invariants hc w) h g⟩,
    (σ.mem_invariants_coind_comp_subtype_iff).2 fun g _ hk ↦
      σ.cosetExtension_mul_right H.subtype c K _ g hk⟩

/-- The extension takes the value `σ h (w q)` at `h * c q * k`. -/
private theorem invariantsCoindExtend_apply (hc : ∀ q, DoubleCoset.mk H K (c q) = q)
    (w : ∀ q, invariants (σ.comp ((mackeySubgroup (c q) K H).subgroupOf H).subtype))
    (g : G) {h : H} {q} (hg : ((h * c q : G) : G ⧸ K) = g) :
    (σ.invariantsCoindExtend hc w).val.val g = σ h (w q) :=
  σ.cosetExtension_eq_of_mk_eq H.subtype c K _ (σ.cosetCompatible_of_mem_invariants hc w) hg

variable (K) in
/-- **Invariants of coinduction.** Evaluation at representatives `c q` of the double cosets
`q ∈ H \ G / K` identifies the `K`-invariants of the coinduced representation `σ.coind H.subtype`
with the product over `H \ G / K` of the vectors of `σ` fixed by `H ∩ c q K (c q)⁻¹`. The inverse
sends a family `w` to the function `h * c q * k ↦ σ h (w q)`
(`Representation.invariantsCoindEquiv_symm_apply`). -/
noncomputable def invariantsCoindEquiv (hc : ∀ q, DoubleCoset.mk H K (c q) = q) :
    invariants ((σ.coind H.subtype).comp K.subtype) ≃ₗ[A]
      ∀ q, invariants (σ.comp ((mackeySubgroup (c q) K H).subgroupOf H).subtype) where
  toFun f q := ⟨f.val.val (c q), σ.coindV_val_mem_invariants_mackeySubgroup f.property (c q)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := σ.invariantsCoindExtend hc
  left_inv f := by
    refine Subtype.ext (Subtype.ext (funext fun g ↦ ?_))
    obtain ⟨h, hg⟩ := exists_mk_mul_eq_of_doubleCosetMk_eq (hc (DoubleCoset.mk H K g))
    rw [σ.invariantsCoindExtend_apply hc _ g hg]
    -- `g = h * c q * k` with `k = (h * c q)⁻¹ * g ∈ K`.
    have hfg := σ.coindV_val_mul_mul_of_mem_invariants f.property h (c (DoubleCoset.mk H K g))
      (QuotientGroup.eq.1 hg)
    rw [mul_inv_cancel_left] at hfg
    exact hfg.symm
  right_inv w := funext fun q ↦ Subtype.ext <|
    (σ.invariantsCoindExtend_apply hc w (c q) (h := 1) (q := q) (by simp)).trans (by simp)

/-- The isomorphism `invariantsCoindEquiv` evaluates at the representative `c q`. -/
@[simp]
theorem coe_invariantsCoindEquiv_apply (hc : ∀ q, DoubleCoset.mk H K (c q) = q)
    (f : invariants ((σ.coind H.subtype).comp K.subtype)) (q : DoubleCoset.Quotient (H : Set G) K) :
    (σ.invariantsCoindEquiv K hc f q : V) = f.val.val (c q) :=
  (rfl)

/-- Two `K`-invariant coinduced functions that agree at representatives `c q` of the double cosets
`q ∈ H \ G / K` are equal. -/
theorem coindV_eq_of_forall_val_eq (hc : ∀ q, DoubleCoset.mk H K (c q) = q)
    {f f' : σ.coindV H.subtype} (hf : f ∈ invariants ((σ.coind H.subtype).comp K.subtype))
    (hf' : f' ∈ invariants ((σ.coind H.subtype).comp K.subtype))
    (h : ∀ q, f.val (c q) = f'.val (c q)) : f = f' :=
  congrArg Subtype.val <| (σ.invariantsCoindEquiv K hc).injective (a₁ := ⟨f, hf⟩) (a₂ := ⟨f', hf'⟩)
    (funext fun q ↦ Subtype.ext <| by
      rw [coe_invariantsCoindEquiv_apply, coe_invariantsCoindEquiv_apply]
      exact h q)

/-- The inverse of `invariantsCoindEquiv` sends a family `w` to the function with value
`σ h (w q)` at every point `g` of the coset `h * c q * K`. -/
theorem invariantsCoindEquiv_symm_apply (hc : ∀ q, DoubleCoset.mk H K (c q) = q)
    (w : ∀ q, invariants (σ.comp ((mackeySubgroup (c q) K H).subgroupOf H).subtype))
    {g : G} {h : H} {q : DoubleCoset.Quotient (H : Set G) K} (hg : ((h * c q : G) : G ⧸ K) = g) :
    ((σ.invariantsCoindEquiv K hc).symm w).val.val g = σ h (w q) :=
  σ.invariantsCoindExtend_apply hc w g hg

/-- The inverse of `invariantsCoindEquiv` takes the value `w q` at the representative `c q`. -/
@[simp]
theorem invariantsCoindEquiv_symm_apply_rep (hc : ∀ q, DoubleCoset.mk H K (c q) = q)
    (w : ∀ q, invariants (σ.comp ((mackeySubgroup (c q) K H).subgroupOf H).subtype))
    (q : DoubleCoset.Quotient (H : Set G) K) :
    ((σ.invariantsCoindEquiv K hc).symm w).val.val (c q) = w q :=
  (σ.invariantsCoindEquiv_symm_apply hc w (h := 1) (q := q) (by simp)).trans (by simp)

/-- **Extension of values along a normal refinement.** Let `K' ≤ K` be subgroups of `G` with `K'`
normal in `K`, and `c q` representatives of the double cosets `q ∈ H \ G / K`. A family of
vectors `x q` fixed by the groups `H ∩ c q K' (c q)⁻¹` extends to a `K'`-invariant coinduced
function whose value at each `g ∈ G` is a translate `σ a (x q)`, where `q` is the double coset of
`g` and `g ∈ a * c q * K`. -/
theorem exists_mem_invariants_coind_forall_apply_eq {K' : Subgroup G} (hK' : K' ≤ K)
    (hK'n : (K'.subgroupOf K).Normal) (hc : ∀ q, DoubleCoset.mk H K (c q) = q)
    (x : DoubleCoset.Quotient (H : Set G) K → V)
    (hx : ∀ q, ∀ h : H, (c q)⁻¹ * h * c q ∈ K' → σ h (x q) = x q) :
    ∃ F' ∈ invariants ((σ.coind H.subtype).comp K'.subtype), ∀ g, ∃ a : H,
      ((a * c (DoubleCoset.mk H K g) : G) : G ⧸ K) = g ∧
        F'.val g = σ a (x (DoubleCoset.mk H K g)) := by
  have hconj : ∀ k ∈ K, ∀ y ∈ K', k * y * k⁻¹ ∈ K' := fun k hk y hy ↦ by
    simpa [Subgroup.mem_subgroupOf] using
      hK'n.conj_mem ⟨y, hK' hy⟩ (Subgroup.mem_subgroupOf.2 hy) ⟨k, hk⟩
  let c' : DoubleCoset.Quotient (H : Set G) K' → G := fun q ↦ q.out
  have hc' : ∀ q, DoubleCoset.mk H K' (c' q) = q := DoubleCoset.out_eq'
  -- Each representative `c' q'` lies in `h q' * c (π q') * K`.
  let π q' := DoubleCoset.mk H K (c' q')
  choose h hh using fun q' ↦ exists_mk_mul_eq_of_doubleCosetMk_eq (hc (π q'))
  have hk q' : ((h q' : G) * c (π q'))⁻¹ * c' q' ∈ K := QuotientGroup.eq.1 (hh q')
  -- The value at `c' q'` is the translate `σ (h q') (x (π q'))`.
  let v q' : invariants (σ.comp ((mackeySubgroup (c' q') K' H).subgroupOf H).subtype) :=
    ⟨σ (h q') (x (π q')), by
      rw [mem_invariants]
      rintro ⟨m, hm⟩
      rw [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff] at hm
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
      let n : H := (h q')⁻¹ * m * h q'
      have hn : (c (π q'))⁻¹ * n * c (π q') =
          (((h q' : G) * c (π q'))⁻¹ * c' q') * ((c' q')⁻¹ * m * c' q') *
            (((h q' : G) * c (π q'))⁻¹ * c' q')⁻¹ := by
        simp only [n, Subgroup.coe_mul, Subgroup.coe_inv]
        group
      have e : m * h q' = h q' * n := by simp [n, mul_assoc]
      rw [← mul_apply_eq_comp, ← map_mul, e, map_mul, mul_apply_eq_comp,
        hx _ n (hn ▸ hconj _ (hk q') _ hm.2)]⟩
  refine ⟨_, ((σ.invariantsCoindEquiv K' hc').symm v).property, fun g ↦ ?_⟩
  obtain ⟨h', hg⟩ := exists_mk_mul_eq_of_doubleCosetMk_eq (hc' (DoubleCoset.mk H K' g))
  set q' := DoubleCoset.mk H K' g
  -- `g` lies in `h' * c' q' * K'`, hence in `h' * h q' * c (π q') * K`.
  have hgK : ((((h' * h q' : H) : G) * c (π q') : G) : G ⧸ K) = g := by
    refine QuotientGroup.eq.2 ?_
    have e : (((h' * h q' : H) : G) * c (π q'))⁻¹ * g =
        (((h q' : G) * c (π q'))⁻¹ * c' q') * (((h' : G) * c' q')⁻¹ * g) := by
      simp only [Subgroup.coe_mul]
      group
    rw [e]
    exact K.mul_mem (hk q') (hK' (QuotientGroup.eq.1 hg))
  have hπ : π q' = DoubleCoset.mk H K g :=
    DoubleCoset.eq.2 ⟨h', h'.property, (h' * c' q')⁻¹ * g, hK' (QuotientGroup.eq.1 hg), by group⟩
  refine ⟨h' * h q', hπ ▸ hgK, ?_⟩
  rw [← hπ, σ.invariantsCoindEquiv_symm_apply hc' v hg, map_mul, mul_apply_eq_comp]

variable (K) in
/-- **Invariants of coinduction when `G = H K`.** If `H * K` is all of `G`, so that every element
of `G` is a product `h * k` with `h ∈ H` and `k ∈ K`, evaluation at `1` identifies the
`K`-invariants of the coinduced representation `σ.coind H.subtype` with the vectors of `σ` fixed
by `H ∩ K`. -/
noncomputable def invariantsCoindEquivOfMulEqUniv (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    invariants ((σ.coind H.subtype).comp K.subtype) ≃ₗ[A]
      invariants (σ.comp (K.subgroupOf H).subtype) :=
  haveI := (subsingleton_doubleCosetQuotient_iff H K).2 hHK
  letI : Unique (DoubleCoset.Quotient (H : Set G) K) :=
    uniqueOfSubsingleton (DoubleCoset.mk H K 1)
  (σ.invariantsCoindEquiv K (c := fun _ ↦ 1) fun _ ↦ Subsingleton.elim _ _).trans <|
    (LinearEquiv.piUnique A _).trans <|
      LinearEquiv.ofEq _ _ (by rw [mackeySubgroup_one, Subgroup.inf_subgroupOf_left])

/-- The isomorphism `invariantsCoindEquivOfMulEqUniv` evaluates at `1`. -/
@[simp]
theorem coe_invariantsCoindEquivOfMulEqUniv_apply (hHK : (H : Set G) * (K : Set G) = Set.univ)
    (f : invariants ((σ.coind H.subtype).comp K.subtype)) :
    (σ.invariantsCoindEquivOfMulEqUniv K hHK f : V) = f.val.val 1 := by
  simp only [invariantsCoindEquivOfMulEqUniv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.piUnique_apply, Equiv.toFun_as_coe, Equiv.piUnique_apply,
    coe_invariantsCoindEquiv_apply]

/-- The inverse of `invariantsCoindEquivOfMulEqUniv` takes the value `w` at `1`. -/
@[simp]
theorem invariantsCoindEquivOfMulEqUniv_symm_apply_one
    (hHK : (H : Set G) * (K : Set G) = Set.univ)
    (w : invariants (σ.comp (K.subgroupOf H).subtype)) :
    ((σ.invariantsCoindEquivOfMulEqUniv K hHK).symm w).val.val 1 = w := by
  rw [← σ.coe_invariantsCoindEquivOfMulEqUniv_apply hHK, LinearEquiv.apply_symm_apply]

/-- The inverse of `invariantsCoindEquivOfMulEqUniv` sends a vector `w` fixed by `H ∩ K` to the
function with value `σ h w` at `h * k`. -/
theorem invariantsCoindEquivOfMulEqUniv_symm_apply_mul
    (hHK : (H : Set G) * (K : Set G) = Set.univ) (w : invariants (σ.comp (K.subgroupOf H).subtype))
    (h : H) {k : G} (hk : k ∈ K) :
    ((σ.invariantsCoindEquivOfMulEqUniv K hHK).symm w).val.val (h * k) = σ h w := by
  simpa using σ.coindV_val_mul_mul_of_mem_invariants
    ((σ.invariantsCoindEquivOfMulEqUniv K hHK).symm w).property h 1 hk

/-! ### Representations trivial on the groups `H ∩ x K x⁻¹` -/

section Family

variable {ι : Type*} {x : ι → G}

/-- **Invariants of coinduction as families of vectors.** Let the elements `x j` represent each
double coset in `H \ G / K` once, and let `σ` be trivial on the groups `H ∩ x j K (x j)⁻¹`.
Evaluation at the `x j` identifies the `K`-invariants of the coinduced representation
`σ.coind H.subtype` with the families `ι → V`. -/
noncomputable def invariantsCoindEquivFun
    (hx : Function.Bijective fun j ↦ DoubleCoset.mk H K (x j))
    (hσ : ∀ j, ∀ h : H, (x j)⁻¹ * h * x j ∈ K → σ h = 1) :
    invariants ((σ.coind H.subtype).comp K.subtype) ≃ₗ[A] (ι → V) :=
  let e := Equiv.ofBijective _ hx
  (σ.invariantsCoindEquiv K (c := x ∘ e.symm) e.apply_symm_apply) ≪≫ₗ
    (LinearEquiv.piCongrRight fun q ↦ LinearEquiv.ofTop _ <|
      -- `σ` is trivial on the group `H ∩ x K x⁻¹` of each representative `x`
      have : IsTrivial (σ.comp ((mackeySubgroup ((x ∘ e.symm) q) K H).subgroupOf H).subtype) :=
        ⟨fun h ↦ hσ _ _ (mem_mackeySubgroup_iff.1 (Subgroup.mem_subgroupOf.1 h.property)).2⟩
      invariants_eq_top _) ≪≫ₗ
    LinearEquiv.funCongrLeft A V e

variable (hx : Function.Bijective fun j ↦ DoubleCoset.mk H K (x j))
  (hσ : ∀ j, ∀ h : H, (x j)⁻¹ * h * x j ∈ K → σ h = 1)

/-- The isomorphism `invariantsCoindEquivFun` evaluates at the representative `x j`. -/
@[simp]
theorem invariantsCoindEquivFun_apply (f : invariants ((σ.coind H.subtype).comp K.subtype))
    (j : ι) : σ.invariantsCoindEquivFun hx hσ f j = f.val.val (x j) := by
  simp [invariantsCoindEquivFun]

/-- The inverse of `invariantsCoindEquivFun` takes the value `w j` at the representative `x j`. -/
@[simp]
theorem invariantsCoindEquivFun_symm_apply_rep (w : ι → V) (j : ι) :
    ((σ.invariantsCoindEquivFun hx hσ).symm w).val.val (x j) = w j := by
  rw [← σ.invariantsCoindEquivFun_apply hx hσ, LinearEquiv.apply_symm_apply]

/-- The inverse of `invariantsCoindEquivFun` sends a family `w` to the function with value
`σ h (w j)` at every point `g` of the coset `h * x j * K`. -/
theorem invariantsCoindEquivFun_symm_apply (w : ι → V) {g : G} {h : H} {j : ι}
    (hg : ((h * x j : G) : G ⧸ K) = g) :
    ((σ.invariantsCoindEquivFun hx hσ).symm w).val.val g = σ h (w j) := by
  rw [σ.coindV_val_eq_of_mem_invariants (Subtype.property _) h (x j) hg,
    σ.invariantsCoindEquivFun_symm_apply_rep]

include hx hσ in
/-- **The dimension of the invariants of coinduction.** If the elements `x j` represent each double
coset in `H \ G / K` once and `σ` is trivial on the groups `H ∩ x j K (x j)⁻¹`, the dimension of
the `K`-invariants of `σ.coind H.subtype` is the number of double cosets times that of `σ`. -/
theorem finrank_invariants_coind [Nontrivial A] [Module.Free A V] :
    Module.finrank A (invariants ((σ.coind H.subtype).comp K.subtype)) =
      Nat.card ι * Module.finrank A V := by
  rw [(σ.invariantsCoindEquivFun hx hσ).finrank_eq, Module.finrank_fun_eq_nat_card_mul]

end Family

/-! ### Support modulo `H` -/

/-- **The support modulo `H` of a `K`-invariant coinduced function.** If `f` is right
`K`-invariant, its support modulo `H` is the union, over the double cosets `q` with
`f (c q) ≠ 0`, of the `K`-orbits `{(k * (c q)⁻¹) H | k ∈ K}` of the cosets `(c q)⁻¹ H`. -/
theorem coindSupport_eq_biUnion (hc : ∀ q, DoubleCoset.mk H K (c q) = q)
    {f : σ.coindV H.subtype} (hf : f ∈ invariants ((σ.coind H.subtype).comp K.subtype)) :
    coindSupport f = ⋃ q ∈ {q | f.val (c q) ≠ 0},
      (fun k : G ↦ ((k * (c q)⁻¹ : G) : G ⧸ H)) '' (K : Set G) := by
  have hK := σ.mem_invariants_coind_comp_subtype_iff.1 hf
  ext x
  simp only [coindSupport_def, mem_iUnion, mem_image, SetLike.mem_coe, Function.mem_support,
    exists_prop]
  constructor
  · rintro ⟨g, hg, rfl⟩
    -- Write `g = h * c q * k`; then `f g = σ h (f (c q))` and `g⁻¹ H = (k⁻¹ * (c q)⁻¹) H`.
    obtain ⟨h, hh, k, hk, e⟩ := DoubleCoset.eq.1 (hc (DoubleCoset.mk H K g))
    generalize DoubleCoset.mk H K g = q at e
    subst e
    have hfg := σ.coindV_val_mul_mul_of_mem_invariants hf ⟨h, hh⟩ (c q) hk
    refine ⟨q, fun h0 ↦ hg (by rw [hfg, h0, map_zero]), k⁻¹, K.inv_mem hk, QuotientGroup.eq.2 ?_⟩
    simpa [mul_assoc] using hh
  · rintro ⟨q, hq, k, hk, rfl⟩
    -- The point `(k * (c q)⁻¹) H` is `g⁻¹ H` for `g = c q * k⁻¹`, and `f g = f (c q)`.
    refine ⟨c q * k⁻¹, by rwa [hK _ _ (K.inv_mem hk)], by simp⟩

end Representation
