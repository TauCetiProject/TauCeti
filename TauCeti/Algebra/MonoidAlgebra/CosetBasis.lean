/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.GroupTheory.Coset.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Finiteness.Projective
import TauCeti.Algebra.Regular.SMul

/-!
# Bases of monoid algebras from right representatives

An injective group homomorphism `p : M →* N` makes `R[N]` free as a left `R[M]`-module, with
scalars acting through `mapDomainRingHom R p`. The basis consists of the inverses of chosen
left-coset representatives of `p.range`, which represent its right cosets.

## Main definitions and results

* `MonoidHom.basisOfRightTransversal`: for a homomorphism `p : M →* N` of monoids, a family
  `t : ι → N` and an equivalence `e : ι × M ≃ N` with `e (i, m) = p m * t i`, the monomials
  at `t i` form a basis over `R[M]` for any semiring `R`. Under these hypotheses,
  `MonoidHom.basisOfRightTransversal_apply`, `MonoidHom.basisOfRightTransversal_repr_single`
  and `MonoidHom.coeff_basisOfRightTransversal_repr` describe the vectors and coordinates.

* `TauCeti.MonoidAlgebra.basisCosets`: the coset basis of `R[N]` over `R[M]`.
* `TauCeti.MonoidAlgebra.coeff_basisCosets_repr`: evaluates arbitrary `m : M` coefficients of the
  `q`-th coordinate in `basisCosets`.
* `TauCeti.MonoidAlgebra.bijective_mapDomain_add_mapDomain_mul_single`: when `p.range` has the
  two right cosets `p.range` and `p.range * g`, every element of `R[N]` is uniquely
  `p(a) + p(b) * g`.
* `Subgroup.restrictSubgroup_finite_free`: `R[G]` is a finite free module over the group algebra
  of a finite-index subgroup.
* `Subgroup.restrictSubgroup_compHom_finite_projective` and
  `Subgroup.restrictSubgroup_compHom_isScalarTower_finite_projective`: restricting a finitely
  generated projective `R[G]`-module to the group algebra of a finite-index subgroup along the
  canonical `RingHom.toModule` and `Module.compHom` actions keeps it finitely generated and
  projective, with the corresponding scalar towers.
* `Subgroup.subsingleton_of_infinite_quotient` and
  `TauCeti.MonoidAlgebra.subsingleton_of_infinite_group`: a finite projective `R[G]`-module that
  is finitely generated over an infinite-index subgroup algebra `R[H]` (or over `R` when `G` is
  infinite) is trivial.
-/

public section

noncomputable section

open MonoidAlgebra

namespace MonoidHom

variable {R M N ι : Type*} [Semiring R] [Monoid M] [Monoid N]
    (p : M →* N) (t : ι → N) (e : ι × M ≃ N) (he : ∀ i m, e (i, m) = p m * t i)

/-- Regroup the coefficients at the exponents indexed by each representative. -/
private def cosetAddEquiv (e : ι × M ≃ N) : (ι →₀ R[M]) ≃+ R[N] :=
  -- MonoidAlgebra.curryAddEquiv requires a monoid on the index type.
  -- A coset space need not have one, so regroup the coefficients in Finsupp.
  (Finsupp.mapRange.addEquiv coeffAddEquiv).trans <|
    Finsupp.curryAddEquiv.symm.trans <| (Finsupp.domCongr e).trans coeffAddEquiv.symm

include he in
/-- Under `e (i, m) = p m * t i`, the summand at `i` is right multiplication by
the monomial at `t i` after extending exponents along `p`. -/
private theorem cosetAddEquiv_single (i : ι) (a : R[M]) :
    cosetAddEquiv e (Finsupp.single i a) = mapDomain p a * single (t i) 1 := by
  induction a using induction_linear with
  | zero => simp
  | add a b ha hb => simp [Finsupp.single_add, ha, hb, mapDomain_add, add_mul]
  | single m r =>
    simp [cosetAddEquiv, Finsupp.curryAddEquiv, Finsupp.curryEquiv, he, single_mul_single]

/-- Regrouping by right representatives respects the left action through `p`. -/
private def cosetLinearEquiv :
    letI := (mapDomainRingHom R p).toModule
    (ι →₀ R[M]) ≃ₗ[R[M]] R[N] := by
  letI := (mapDomainRingHom R p).toModule
  refine { cosetAddEquiv e with map_smul' := ?_ }
  intro a x
  simp only [AddEquiv.toFun_eq_coe, RingHom.id_apply]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [smul_add, hx, hy]
  | single i b =>
    rw [Finsupp.smul_single, smul_eq_mul, cosetAddEquiv_single p t e he,
      cosetAddEquiv_single p t e he, RingHom.toModule_smul]
    simp [mapDomainRingHom_apply, mapDomain_mul, mul_assoc]

/-- For monoids `M` and `N`, suppose the equivalence `e : ι × M ≃ N` sends `(i,m)` to
`p m * t i`. The monomials at the representatives `t i` form a basis of `R[N]` over
`R[M]` acting on the left through `mapDomainRingHom R p`. -/
def basisOfRightTransversal (R : Type*) [Semiring R] :
    letI := (mapDomainRingHom R p).toModule
    Module.Basis ι R[M] R[N] := by
  letI := (mapDomainRingHom R p).toModule
  exact ⟨(p.cosetLinearEquiv t e he).symm⟩

/-- For the decomposition `e (i, m) = p m * t i`, the basis vector at `i` is the monomial
at the representative `t i`. -/
@[simp]
theorem basisOfRightTransversal_apply (i : ι) :
    p.basisOfRightTransversal t e he R i = single (t i) (1 : R) := by
  simp [basisOfRightTransversal, Module.Basis.coe_ofRepr, cosetLinearEquiv,
    cosetAddEquiv_single p t e he]

/-- In the decomposition `e (i, m) = p m * t i`, the monomial at `p m * t i` has just
one coordinate, at `i`. -/
@[simp]
theorem basisOfRightTransversal_repr_single (i : ι) (m : M) (r : R) :
    let _ := (mapDomainRingHom R p).toModule
    (p.basisOfRightTransversal t e he R).repr (single (p m * t i) r) =
      Finsupp.single i (single m r) := by
  let _ := (mapDomainRingHom R p).toModule
  rw [← he]
  simp [basisOfRightTransversal, cosetLinearEquiv, cosetAddEquiv, Finsupp.curryAddEquiv,
    Finsupp.curryEquiv, Finsupp.curry_single]

/-- For `e (i, m) = p m * t i`, the coefficient at `m` in coordinate `i` is the ambient
coefficient at `p m * t i`. -/
@[simp]
theorem coeff_basisOfRightTransversal_repr (x : R[N]) (i : ι) (m : M) :
    let _ := (mapDomainRingHom R p).toModule
    ((p.basisOfRightTransversal t e he R).repr x i).coeff m = x.coeff (p m * t i) := by
  let _ := (mapDomainRingHom R p).toModule
  simp [basisOfRightTransversal, cosetLinearEquiv, cosetAddEquiv,
    Finsupp.curry_apply, he]

end MonoidHom

namespace TauCeti.MonoidAlgebra

variable {R M N : Type*} [Semiring R] [Group M] [Group N]

variable (R)

/-- Inverses of left-coset representatives form a basis of the target group algebra over the
source of an injective group-algebra map. These inverses represent the right cosets, as required
for the left scalar action through `mapDomainRingHom R p`. -/
def basisCosets (p : M →* N) (hp : Function.Injective p) :
    letI := (mapDomainRingHom R p).toModule
    Module.Basis (N ⧸ p.range) R[M] R[N] := by
  letI := (mapDomainRingHom R p).toModule
  exact p.basisOfRightTransversal (fun q : N ⧸ p.range ↦ q.out⁻¹)
    (p.quotientRangeProdEquiv hp) (p.quotientRangeProdEquiv_apply hp) R

/-- The coset basis vector is the monomial at the inverse of the chosen representative. -/
@[simp]
theorem basisCosets_apply (p : M →* N) (hp : Function.Injective p) (q : N ⧸ p.range) :
    basisCosets R p hp q = single q.out⁻¹ (1 : R) := by
  simp only [basisCosets, MonoidHom.basisOfRightTransversal_apply]

/-- In `basisCosets R p hp`, the `R[M]`-coordinates of `single (p m * q.out⁻¹) r` are supported at
`q` with value `single m r`. -/
@[simp]
theorem basisCosets_repr_single (p : M →* N) (hp : Function.Injective p)
    (q : N ⧸ p.range) (m : M) (r : R) :
    letI := (mapDomainRingHom R p).toModule
    (basisCosets R p hp).repr (single (p m * q.out⁻¹) r) = Finsupp.single q (single m r) := by
  simp only [basisCosets, MonoidHom.basisOfRightTransversal_repr_single]

/-- In `basisCosets R p hp`, the `m`-th coefficient of the `q`-th `R[M]`-coordinate of `x : R[N]`
is `x.coeff (p m * q.out⁻¹)`. -/
@[simp]
theorem coeff_basisCosets_repr (p : M →* N) (hp : Function.Injective p) (x : R[N])
    (q : N ⧸ p.range) (m : M) :
    letI := (mapDomainRingHom R p).toModule
    ((basisCosets R p hp).repr x q).coeff m = x.coeff (p m * q.out⁻¹) := by
  simp only [basisCosets, MonoidHom.coeff_basisOfRightTransversal_repr]

/-- Extending exponents along an injective homomorphism of commutative groups preserves and
reflects regularity. -/
theorem _root_.MonoidAlgebra.isRegular_mapDomainRingHom_iff
    {S G H : Type*} [CommSemiring S] [CommGroup G] [CommGroup H]
    (p : G →* H) (hp : Function.Injective p)
    {a : S[G]} : IsRegular (mapDomainRingHom S p a) ↔ IsRegular a := by
  simp only [Commute.isRegular_iff (Commute.all _)]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · apply mapDomain_injective hp
    apply h
    simpa only [map_mul, mapDomainRingHom_apply] using congrArg (mapDomainRingHom S p) hxy
  · let _ := (mapDomainRingHom S p).toModule
    let b := basisCosets S p hp
    apply b.repr.injective
    ext1 q
    apply h
    have hxy' : a • x = a • y := by
      rw [RingHom.toModule_smul, RingHom.toModule_smul]
      exact hxy
    simpa only [LinearEquiv.map_smul, _root_.smul_apply, smul_eq_mul] using
      congrArg (fun z ↦ b.repr z q) hxy'

/-- Extending exponents along an injective homomorphism of additive commutative groups
preserves and reflects regularity. -/
theorem _root_.AddMonoidAlgebra.isRegular_mapDomainRingHom_iff
    {S G H : Type*} [CommSemiring S] [AddCommGroup G] [AddCommGroup H]
    (p : G →+ H) (hp : Function.Injective p) {a : AddMonoidAlgebra S G} :
    IsRegular (AddMonoidAlgebra.mapDomainRingHom S p a) ↔ IsRegular a := by
  let eG := AddMonoidAlgebra.toMultiplicativeAlgEquiv S S G
  let eH := AddMonoidAlgebra.toMultiplicativeAlgEquiv S S H
  have hcomm : eH.toAlgHom.comp (AddMonoidAlgebra.mapDomainAlgHom S S p) =
      (mapDomainAlgHom S S p.toMultiplicative).comp eG.toAlgHom := by
    ext g
    simp [eG, eH]
  have h (x : AddMonoidAlgebra S G) :
      eH (AddMonoidAlgebra.mapDomainRingHom S p x) =
        mapDomainRingHom S p.toMultiplicative (eG x) :=
    DFunLike.congr_fun hcomm x
  rw [← TauCeti.isRegular_map_iff eH, h,
    _root_.MonoidAlgebra.isRegular_mapDomainRingHom_iff p.toMultiplicative hp,
    TauCeti.isRegular_map_iff eG]

/-- **Finiteness over the algebra of a finite-index subgroup.** For a subgroup `S` of finite
index in `G`, `R[G]` is a finitely generated `R[S]`-module through
`mapDomainRingHom R S.subtype`: the coset basis (`TauCeti.MonoidAlgebra.basisCosets`) exhibits
it as a free module of finite rank. -/
theorem _root_.Subgroup.mapDomainRingHom_moduleFinite_of_finiteIndex {R : Type*}
    [Semiring R] {G : Type*} [Group G] (S : Subgroup G) [S.FiniteIndex] :
    letI := (mapDomainRingHom R S.subtype).toModule
    Module.Finite (MonoidAlgebra R ↥S) (MonoidAlgebra R G) := by
  let := (mapDomainRingHom R S.subtype).toModule
  have : Finite (G ⧸ S.subtype.range) := by
    rw [Subgroup.range_subtype]; infer_instance
  exact Module.Finite.of_basis (basisCosets R S.subtype S.subtype_injective)

/-- Every coset `H g⁻¹` arising from the support of `f x`, for `x` in the `R[H]`-span of `s`,
already appears in the finite set of cosets coming from the generators `m ∈ s`. -/
private theorem quotient_inv_mem_biUnion_support_of_mem_span {G : Type*} [Group G]
    (H : Subgroup G) [DecidableEq (G ⧸ H)] {P : Type*} [AddCommMonoid P] [Module R[G] P]
    [Module R[H] P] (hP : ∀ (r : R[H]) (p : P), r • p = mapDomainRingHom R H.subtype r • p)
    (f : P →ₗ[R[G]] R[G]) (s : Finset P) {x : P} (hx : x ∈ Submodule.span R[H] (s : Set P))
    {g : G} (hg : g ∈ (f x).coeff.support) :
    (QuotientGroup.mk g⁻¹ : G ⧸ H) ∈
      s.biUnion fun m ↦ (f m).coeff.support.image fun g₀ ↦ QuotientGroup.mk g₀⁻¹ := by
  classical
  induction hx using Submodule.span_induction generalizing g with
  | mem m hm => exact Finset.mem_biUnion.2 ⟨m, hm, Finset.mem_image_of_mem _ hg⟩
  | zero => simp at hg
  | add x y _ _ hx hy =>
    rw [map_add, coeff_add] at hg
    exact (Finset.mem_union.1 (Finsupp.support_add hg)).elim (hx ·) (hy ·)
  | smul c x _ hx =>
    induction c using induction_linear generalizing g with
    | zero => simp at hg
    | add c₁ c₂ hc₁ hc₂ =>
      rw [add_smul, map_add, coeff_add] at hg
      exact (Finset.mem_union.1 (Finsupp.support_add hg)).elim (hc₁ ·) (hc₂ ·)
    | single h a =>
      have himg : f (single h a • x) = single (h : G) a * f x := by
        rw [hP, map_smul]; simp [smul_eq_mul]
      rw [himg, Finsupp.mem_support_iff, coeff_single_mul_apply] at hg
      have hq : (QuotientGroup.mk g⁻¹ : G ⧸ H) = QuotientGroup.mk ((h : G)⁻¹ * g)⁻¹ :=
        QuotientGroup.eq.2 (by simp)
      exact hq ▸ hx (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hg))

section
variable {R}

/-- If `G ⧸ H` is infinite, any finite projective `R[G]`-module that is finitely generated over
`R[H]` is trivial. -/
theorem _root_.Subgroup.subsingleton_of_infinite_quotient {G : Type*} [Group G] (H : Subgroup G)
    [Infinite (G ⧸ H)] (P : Type*) [AddCommMonoid P] [Module R[G] P] [Module R[H] P]
    [Module.Finite R[G] P] [Module.Projective R[G] P] [Module.Finite R[H] P]
    (hP : ∀ (r : R[H]) (p : P), r • p = mapDomainRingHom R H.subtype r • p) :
    Subsingleton P := by
  classical
  obtain ⟨r, π, i, -, -, hπi⟩ := Module.Finite.exists_comp_eq_id_of_projective R[G] P
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R[H]) (M := P)
  refine (subsingleton_iff_forall_eq 0).2 fun p ↦ ?_
  -- The `R[H]`-generators bound the right-coset support of `i x k` to a finite set `S`;
  -- translating `p` by `q.out⁻¹ * g₁⁻¹` moves `g₁` to a coset `q ∉ S`, a contradiction.
  have hip : i p = 0 := by
    funext k; by_contra hne
    obtain ⟨g₁, hg₁⟩ := Finsupp.support_nonempty_iff.2 (coeff_eq_zero.not.2 hne)
    let ik : P →ₗ[R[G]] R[G] := (LinearMap.proj k).comp i
    let S : Finset (G ⧸ H) :=
      s.biUnion fun m ↦ (ik m).coeff.support.image fun g₀ ↦ QuotientGroup.mk g₀⁻¹
    obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset S
    have ht : q.out⁻¹ * g₁⁻¹ * g₁ ∈ (ik (single (q.out⁻¹ * g₁⁻¹) (1 : R) • p)).coeff.support := by
      rw [LinearMap.comp_apply, LinearMap.proj_apply, map_smul, Pi.smul_apply, smul_eq_mul,
        Finsupp.mem_support_iff, coeff_single_mul_apply, inv_mul_cancel_left, one_mul]
      exact Finsupp.mem_support_iff.1 hg₁
    have hx : single (q.out⁻¹ * g₁⁻¹) (1 : R) • p ∈ Submodule.span R[H] (s : Set P) :=
      hs.symm ▸ Submodule.mem_top
    exact hq ((by simp : (QuotientGroup.mk (q.out⁻¹ * g₁⁻¹ * g₁)⁻¹ : G ⧸ H) = q) ▸
      quotient_inv_mem_biUnion_support_of_mem_span R H hP ik s hx ht)
  simpa [hip] using (LinearMap.congr_fun hπi p).symm

end

/-- If `G` is infinite, any finite projective `R[G]`-module that is finitely generated over `R` is
trivial. -/
theorem subsingleton_of_infinite_group (G : Type*) [Group G] [Infinite G]
    (P : Type*) [AddCommMonoid P] [Module R P] [Module R[G] P] [IsScalarTower R R[G] P]
    [Module.Finite R[G] P] [Module.Projective R[G] P] [Module.Finite R P] :
    Subsingleton P := by
  let H : Subgroup G := ⊥
  let _ : Module R[H] P := Module.compHom P (mapDomainRingHom R H.subtype)
  have : Infinite (G ⧸ H) :=
    Infinite.of_injective _ (QuotientGroup.quotientBot (G := G)).symm.injective
  have : IsScalarTower R R[H] P := ⟨fun c r p ↦
    (congrArg (· • p) (mapDomain_smul H.subtype c r)).trans (smul_assoc c _ p)⟩
  have : Module.Finite R[H] P := Module.Finite.of_restrictScalars_finite R R[H] P
  exact H.subsingleton_of_infinite_quotient (R := R) P fun _ _ ↦ rfl

variable {R}

/-- **A group algebra over a subgroup with two right cosets.** Let `p : M →* N` be injective and
let `g ∉ p.range` be such that every element of `N` lies in `p.range` or in `p.range * g`, so that
these are the two right cosets of `p.range`. Then every element of `R[N]` is uniquely
`p(a) + p(b) * g` with `a, b ∈ R[M]`: as a module over `R[M]` through `mapDomain p`, `R[N]` is
free with basis `1, g`. -/
theorem bijective_mapDomain_add_mapDomain_mul_single (p : M →* N) (hp : Function.Injective p)
    {g : N} (hg : g ∉ p.range) (h : ∀ x, x ∈ p.range ∨ x * g⁻¹ ∈ p.range) :
    Function.Bijective fun ab : R[M] × R[M] ↦
      mapDomain p ab.1 + mapDomain p ab.2 * single g (1 : R) := by
  -- The coefficients at `p m` and `p m * g` read off the two components.
  have h₁ (a b : R[M]) (m : M) :
      (mapDomain p a + mapDomain p b * single g (1 : R)).coeff (p m) = a.coeff m := by
    have : p m * g⁻¹ ∉ Set.range p := by
      rintro ⟨k, hk⟩
      exact hg ⟨k⁻¹ * m, by simp [hk]⟩
    simp [coeff_mul_single_apply, Finsupp.mapDomain_apply_of_injective hp,
      Finsupp.mapDomain_of_notMem_range _ _ this]
  have h₂ (a b : R[M]) (m : M) :
      (mapDomain p a + mapDomain p b * single g (1 : R)).coeff (p m * g) = b.coeff m := by
    have : p m * g ∉ Set.range p := by
      rintro ⟨k, hk⟩
      exact hg ⟨m⁻¹ * k, by simp [hk]⟩
    simp [coeff_mul_single_apply, Finsupp.mapDomain_apply_of_injective hp,
      Finsupp.mapDomain_of_notMem_range _ _ this]
  refine ⟨fun ⟨a, b⟩ ⟨a', b'⟩ hab ↦ ?_, fun u ↦ ?_⟩
  · have hc (x : N) := congrArg (fun v : R[N] ↦ v.coeff x) hab
    refine Prod.ext (coeff_injective (Finsupp.ext fun m ↦ ?_))
      (coeff_injective (Finsupp.ext fun m ↦ ?_))
    · simpa only [h₁] using hc (p m)
    · simpa only [h₂] using hc (p m * g)
  · refine ⟨(ofCoeff (u.coeff.comapDomain p hp.injOn),
      ofCoeff (u.coeff.comapDomain (fun m ↦ p m * g) ((mul_left_injective g).comp hp).injOn)), ?_⟩
    refine coeff_injective (Finsupp.ext fun x ↦ ?_)
    rcases h x with ⟨m, rfl⟩ | ⟨m, hm⟩
    · rw [h₁]
      simp
    · obtain rfl : x = p m * g := by rw [hm, inv_mul_cancel_right]
      rw [h₂]
      simp

end TauCeti.MonoidAlgebra

namespace MonoidHom

/-- **Projectivity over the algebra of an injective group homomorphism.** For an injective
homomorphism `p : M →* N` of groups, `R[N]` is a projective `R[M]`-module through
`MonoidAlgebra.mapDomainRingHom R p`: the coset basis
(`TauCeti.MonoidAlgebra.basisCosets`) exhibits it as a free module. -/
theorem mapDomainRingHom_moduleProjective_of_injective {R : Type*} [Semiring R] {M N : Type*}
    [Group M] [Group N] (p : M →* N) (hp : Function.Injective p) :
    letI := (MonoidAlgebra.mapDomainRingHom R p).toModule
    Module.Projective (MonoidAlgebra R M) (MonoidAlgebra R N) := by
  let := (MonoidAlgebra.mapDomainRingHom R p).toModule
  exact Module.Projective.of_basis (TauCeti.MonoidAlgebra.basisCosets R p hp)

end MonoidHom

namespace MonoidAlgebra

variable {R : Type*} [Semiring R] {G : Type*} [Group G]

/-- For a finite-index subgroup `C`, the group algebra `R[G]` is a finite free `R[C]`-module along
the canonical `RingHom.toModule` action, with basis `TauCeti.MonoidAlgebra.basisCosets`, and this
action makes `R[C]`, `R[G]`, `R[G]` a scalar tower. -/
theorem _root_.Subgroup.restrictSubgroup_finite_free (C : Subgroup G) [C.FiniteIndex] :
    letI : Module R[C] R[G] := (mapDomainRingHom R C.subtype).toModule
    IsScalarTower R[C] R[G] R[G] ∧ Module.Finite R[C] R[G] ∧ Module.Free R[C] R[G] := by
  let _ : Module R[C] R[G] := (mapDomainRingHom R C.subtype).toModule
  exact ⟨⟨fun _ s t ↦ mul_assoc _ s t⟩, C.mapDomainRingHom_moduleFinite_of_finiteIndex,
    .of_basis (TauCeti.MonoidAlgebra.basisCosets R C.subtype C.subtype_injective)⟩

/-- Restricting a finitely generated projective `R[G]`-module `X` to the group algebra of a
finite-index subgroup `C` along the canonical `RingHom.toModule` and `Module.compHom` actions
gives a finitely generated projective `R[C]`-module, with compatible `R[C]`-`R[G]` scalar towers. -/
theorem _root_.Subgroup.restrictSubgroup_compHom_finite_projective (C : Subgroup G)
    [C.FiniteIndex] (X : Type*) [AddCommMonoid X] [Module R[G] X]
    [Module.Finite R[G] X] [Module.Projective R[G] X] :
    letI : Module R[C] R[G] := (mapDomainRingHom R C.subtype).toModule
    letI : Module R[C] X := Module.compHom X (mapDomainRingHom R C.subtype)
    IsScalarTower R[C] R[G] R[G] ∧ IsScalarTower R[C] R[G] X ∧
      Module.Finite R[C] X ∧ Module.Projective R[C] X := by
  let φ : R[C] →+* R[G] := mapDomainRingHom R C.subtype
  let _ : Module R[C] R[G] := φ.toModule
  let _ : Module R[C] X := Module.compHom X φ
  obtain ⟨hAA, _, _⟩ := C.restrictSubgroup_finite_free (R := R)
  have hAX : IsScalarTower R[C] R[G] X := ⟨fun r s x ↦ mul_smul (φ r) s x⟩
  exact ⟨hAA, hAX, .trans R[G] X, .trans R[C] R[G] X⟩

/-- Restricting a finitely generated projective `R[G]`-module `X` to the group algebra of a
finite-index subgroup `C` along the canonical `RingHom.toModule` and `Module.compHom` actions
gives a finitely generated projective `R[C]`-module on which `R` and `R[G]` act compatibly. -/
theorem _root_.Subgroup.restrictSubgroup_compHom_isScalarTower_finite_projective (C : Subgroup G)
    [C.FiniteIndex] (X : Type*) [AddCommMonoid X] [Module R X] [Module R[G] X]
    [IsScalarTower R R[G] X] [Module.Finite R[G] X] [Module.Projective R[G] X] :
    letI : Module R[C] R[G] := (mapDomainRingHom R C.subtype).toModule
    letI : Module R[C] X := Module.compHom X (mapDomainRingHom R C.subtype)
    IsScalarTower R[C] R[G] R[G] ∧ IsScalarTower R[C] R[G] X ∧ IsScalarTower R R[C] X ∧
      Module.Finite R[C] X ∧ Module.Projective R[C] X := by
  let _ : Module R[C] R[G] := (mapDomainRingHom R C.subtype).toModule
  let _ : Module R[C] X := Module.compHom X (mapDomainRingHom R C.subtype)
  obtain ⟨hAA, hAX, hfin, hproj⟩ := C.restrictSubgroup_compHom_finite_projective (R := R) X
  refine ⟨hAA, hAX, ⟨fun a r x ↦ ?_⟩, hfin, hproj⟩
  exact (congrArg (· • x) (mapDomain_smul C.subtype a r)).trans (smul_assoc a _ x)

end MonoidAlgebra
