/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Regular.IsSMulRegular

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Module.Submodule.Map

/-!
# Basic facts about quotient modules

A surjective linear map `f : M → M₂` sending `p` into `q` induces a surjective map `M ⧸ p → M₂ ⧸ q`,
and the induced map is injective exactly when `f⁻¹(q) ≤ p`. A linear map `f` inducing a map `c` on
quotients sends `p` into `q`, its quotient map is `c`, and `p = f⁻¹(q)` when `c` is injective. The
quotient by a submodule is torsion-free exactly when the submodule is saturated, that is, contains
every element of which it contains a multiple by a regular scalar. A linear map that vanishes at
every `v` with `Φ v ∈ N` vanishes on the inverse image `Φ⁻¹(N)`, and so descends through the
quotient by that inverse image. A scalar `p` kills the quotient of `V` by `Φ⁻¹(N)` as soon as `Φ`
sends every multiple `p • v` into `N`. When the image of `W` under `d` and `S` span the target and
`W` has the dimension of the quotient by `S`, the onto map `W → N ⧸ S` is injective, so `0` is the
only vector of `W` sent into `S`. In general the vectors of `W` sent into `S` form its kernel, of
dimension `dim W - dim (N ⧸ S)`. A spanning family of a vector space has a subfamily whose images
form a basis of the quotient by any submodule.

## Main results

* `Submodule.quotientAddSubgroupEquiv`: the quotient by the underlying additive subgroup is
  additively equivalent to the submodule quotient.
* `Submodule.multiplicativeQuotientEquiv`: the multiplicative tag of a quotient module
  agrees with the quotient group by the tagged submodule.
* `Submodule.Quotient.mk_span_singleton_self`: the class of a vector modulo its own span is zero.
* `Submodule.mapQ_surjective`: induced maps on quotients preserve surjectivity.
* `Submodule.mapQ_injective_iff`: the map `M ⧸ p → M₂ ⧸ q` induced by `f` is injective exactly
  when `f⁻¹(q) ≤ p`.
* `Submodule.isUnit_restrict_and_mapQ`: over a ring with the Orzech property, an automorphism
  preserving a submodule with finitely generated quotient induces automorphisms on both pieces.
* `Submodule.le_comap_of_mkQ_apply_eq`, `Submodule.mapQ_eq_of_mkQ_apply_eq`,
  `Submodule.eq_comap_of_mkQ_apply_eq_of_injective`: a linear map `f` inducing
  `c : M ⧸ p → M₂ ⧸ q` sends `p` into `q` with quotient map `c`, and `p = f⁻¹(q)` when `c` is
  injective.
* `Submodule.isTorsionFree_quotient_iff`: a submodule has torsion-free quotient if and only if
  it is saturated.
* `Submodule.isTorsionFree_quotient_comap`: pulling back a submodule with torsion-free quotient
  along a linear map preserves torsion-freeness of the quotient.
* `Submodule.isTorsionFree_quotient_comap_restrictScalars`: the preimage of a subspace
  under a linear map over a subring has torsion-free quotient.
* `LinearMap.isTorsionFree_quotient_ker`: the quotient by the kernel of a linear map into a
  torsion-free module is torsion-free.
* `Submodule.surjective_mkQ_comp_comp_subtype_of_map_sup_eq_top`: a linear map restricted to `W`,
  followed by the quotient by `S`, is onto when the image of `W` and `S` span the target.
* `Submodule.eq_zero_of_map_sup_eq_top_of_finrank_eq`: if moreover `W` has the dimension of the
  quotient by `S`, then `0` is the only vector of `W` sent into `S`.
* `Submodule.finrank_inf_comap_add_finrank_quotient_of_map_sup_eq_top`: when the image of `W`
  and `S` span the target, the vectors of `W` sent into `S` have dimension
  `dim W - dim (N ⧸ S)`.
* `Submodule.exists_linearIndependent_mkQ`: a spanning family has a subfamily whose images form a
  basis of the quotient by a given submodule.
* `LinearMap.quotientComapEquivOfSupEqTop`: a linear map `f` whose range spans the target together
  with `W` induces an isomorphism `M ⧸ f⁻¹(W) ≃ N ⧸ W`.
* `Submodule.comap_le_ker`: a linear map vanishing at the `v` with `Φ v ∈ N` vanishes on
  `Φ⁻¹(N)`.
* `Submodule.smul_quotient_comap_eq_zero`: if `Φ (p • v) ∈ N` for all `v`, then `p` kills
  `V ⧸ Φ⁻¹(N)`.
* `Submodule.commute_mapQ`, `Submodule.mapQ_sub_algebraMap`: commuting endomorphisms preserving
  `p` induce commuting endomorphisms of `M ⧸ p`, and `T - c` induces the endomorphism induced by
  `T`, minus `c`.
* `Submodule.finrank_sub_card_le_finrank_quotient_span_range`: the span of a finite family
  `v : ι → M` has corank at least `finrank R M - card ι`, over any ring with rank-nullity.

## References

* `Submodule.finrank_sub_card_le_finrank_quotient_span_range` is adapted from B. Braams,
  `lean-POLY`, file `POLY/FiniteField/ChevalleyWarning.lean`,
  <https://github.com/bjbraams/lean-POLY>.
-/

public section

universe u

namespace Submodule

/-- A submodule quotient and the quotient by its underlying additive subgroup use the same
coset relation. -/
def quotientAddSubgroupEquiv {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (P : Submodule R M) : (M ⧸ P.toAddSubgroup) ≃+ (M ⧸ P) :=
  AddEquiv.refl _

/-- The additive subgroup quotient comparison preserves the coset representative. -/
@[simp] theorem quotientAddSubgroupEquiv_mk {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (P : Submodule R M) (x : M) :
    P.quotientAddSubgroupEquiv (QuotientAddGroup.mk x) = Quotient.mk x :=
  AddEquiv.refl_apply _

/-- The additive and multiplicative quotients use the same coset relation. -/
def multiplicativeQuotientEquiv {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) :
    Multiplicative (M ⧸ S) ≃* Multiplicative M ⧸ S.toAddSubgroup.toSubgroup :=
  MulEquiv.refl _

/-- The multiplicative quotient equivalence preserves the coset representative. -/
@[simp] theorem multiplicativeQuotientEquiv_mk {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (S : Submodule R M) (x : M) :
    S.multiplicativeQuotientEquiv (Multiplicative.ofAdd (Submodule.Quotient.mk x)) =
      QuotientGroup.mk (Multiplicative.ofAdd x) :=
  MulEquiv.refl_apply _

variable {R M R₂ M₂ : Type*} [Ring R] [AddCommGroup M] [Module R M] [Ring R₂] [AddCommGroup M₂]
  [Module R₂ M₂] {τ₁₂ : R →+* R₂} (p : Submodule R M) (q : Submodule R₂ M₂)

/-- The generating vector has zero class modulo its span. -/
@[simp] theorem Quotient.mk_span_singleton_self {b : M} : (Quotient.mk b : M ⧸ R ∙ b) = 0 :=
  (Quotient.mk_eq_zero _).mpr (mem_span_singleton_self b)

/-- Surjectivity of a linear map implies surjectivity of the map it induces on quotients. -/
theorem mapQ_surjective (f : M →ₛₗ[τ₁₂] M₂) (h : p ≤ comap f q) (hf : Function.Surjective f) :
    Function.Surjective (p.mapQ q f h) := by
  rintro ⟨y⟩
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨Quotient.mk x, rfl⟩

/-- The map `M ⧸ p → M₂ ⧸ q` induced by `f` is injective exactly when the inverse image of `q`
under `f` lies in `p`. -/
theorem mapQ_injective_iff (f : M →ₛₗ[τ₁₂] M₂) (h : p ≤ comap f q) :
    Function.Injective (p.mapQ q f h) ↔ comap f q ≤ p := by
  rw [← LinearMap.ker_eq_bot, ker_mapQ, ← le_bot_iff, map_le_iff_le_comap, comap_bot, ker_mkQ]

/-- Over a ring with the Orzech property, an invertible endomorphism induces invertible maps
on a stable submodule and its quotient whenever the quotient is finitely generated. -/
theorem isUnit_restrict_and_mapQ [OrzechProperty R] (p : Submodule R M) [Module.Finite R (M ⧸ p)]
    {f : M →ₗ[R] M} (hp : p ≤ p.comap f) (hf : IsUnit f) :
    IsUnit (f.restrict hp) ∧ IsUnit (p.mapQ p f hp) := by
  rw [Module.End.isUnit_iff] at hf ⊢
  have hq := OrzechProperty.bijective_of_surjective_endomorphism _
    (p.mapQ_surjective p f hp hf.surjective)
  have hpre := (p.mapQ_injective_iff p f hp).mp hq.injective
  have hb : Set.BijOn f (p.comap f) p := hf.bijOn_preimage
  rw [le_antisymm hpre hp] at hb
  exact ⟨(LinearMap.bijective_restrict_iff _).2 hb, (Module.End.isUnit_iff _).mpr hq⟩

variable {p q} in
/-- A linear map `f` inducing a map `c : M ⧸ p → M₂ ⧸ q` on quotients, in the sense that
`q.mkQ (f v) = c (p.mkQ v)` for all `v`, sends `p` into `q`. -/
theorem le_comap_of_mkQ_apply_eq {f : M →ₛₗ[τ₁₂] M₂} {c : (M ⧸ p) →ₛₗ[τ₁₂] M₂ ⧸ q}
    (h : ∀ v, q.mkQ (f v) = c (p.mkQ v)) : p ≤ comap f q := fun v hv ↦ by
  rw [mem_comap, ← Quotient.mk_eq_zero, ← mkQ_apply, h, mkQ_apply, (Quotient.mk_eq_zero p).2 hv,
    map_zero]

variable {p q} in
/-- A linear map `f` inducing a map `c : M ⧸ p → M₂ ⧸ q` on quotients, in the sense that
`q.mkQ (f v) = c (p.mkQ v)` for all `v`, has `c` as its quotient map. -/
theorem mapQ_eq_of_mkQ_apply_eq {f : M →ₛₗ[τ₁₂] M₂} {c : (M ⧸ p) →ₛₗ[τ₁₂] M₂ ⧸ q}
    (h : ∀ v, q.mkQ (f v) = c (p.mkQ v)) (hle : p ≤ comap f q) : p.mapQ q f hle = c :=
  linearMap_qext _ (LinearMap.ext h)

variable {p q} in
/-- If moreover the map `c` induced on quotients is injective, then `p` is exactly the inverse
image of `q` under `f`. -/
theorem eq_comap_of_mkQ_apply_eq_of_injective {f : M →ₛₗ[τ₁₂] M₂}
    {c : (M ⧸ p) →ₛₗ[τ₁₂] M₂ ⧸ q} (h : ∀ v, q.mkQ (f v) = c (p.mkQ v))
    (hc : Function.Injective c) : p = comap f q :=
  (le_comap_of_mkQ_apply_eq h).antisymm fun v hv ↦ by
    rw [← Quotient.mk_eq_zero, ← mkQ_apply]
    refine hc ?_
    rw [← h, map_zero, mkQ_apply, (Quotient.mk_eq_zero q).2 hv]

/-- The quotient by a submodule is torsion-free if and only if the submodule contains every
element of which it contains a multiple by a regular scalar. Over a domain the regular scalars
are exactly the nonzero ones, see `isRegular_iff_ne_zero`. -/
theorem isTorsionFree_quotient_iff {S : Submodule R M} :
    Module.IsTorsionFree R (M ⧸ S) ↔ ∀ (c : R) (z : M), IsRegular c → c • z ∈ S → z ∈ S :=
  ⟨fun _ c _ hc ↦ (isSMulRegular_quotient_iff_mem_of_smul_mem S c).mp hc.isSMulRegular _,
    fun hS ↦ ⟨fun c hc ↦ (isSMulRegular_quotient_iff_mem_of_smul_mem S c).mpr (hS c · hc)⟩⟩

/-- Pulling back a submodule with torsion-free quotient along a linear map preserves
torsion-freeness of the quotient. -/
theorem isTorsionFree_quotient_comap {N : Type*} [AddCommGroup N] [Module R N]
    (D : Submodule R N) (f : M →ₗ[R] N) [Module.IsTorsionFree R (N ⧸ D)] :
    Module.IsTorsionFree R (M ⧸ D.comap f) :=
  isTorsionFree_quotient_iff.mpr fun c z hc h ↦
    isTorsionFree_quotient_iff.mp ‹_› c (f z) hc (by simpa using h)

/-- Over a subring of a field, the preimage of a subspace under a linear map is saturated.
In particular, a submodule modulo its intersection with a subspace is torsion-free. -/
instance isTorsionFree_quotient_comap_restrictScalars {O E V N : Type*}
    [CommRing O] [Field E] [Algebra O E] [FaithfulSMul O E]
    [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
    [AddCommGroup N] [Module O N] (W : Submodule E V) (f : N →ₗ[O] V) :
    Module.IsTorsionFree O (N ⧸ (W.restrictScalars O).comap f) := by
  have := IsDomain.of_faithfulSMul O E
  have := Module.IsTorsionFree.trans_faithfulSMul O E (V ⧸ W)
  have : Module.IsTorsionFree O (V ⧸ W.restrictScalars O) :=
    (Submodule.Quotient.restrictScalarsEquiv O W).injective.moduleIsTorsionFree _ (map_smul _)
  exact Submodule.isTorsionFree_quotient_comap _ _

/-- A linear map `d` restricted to `W`, followed by the quotient by `S`, is onto when the image of
`W` under `d` and `S` span the target. -/
theorem surjective_mkQ_comp_comp_subtype_of_map_sup_eq_top {N : Type*} [AddCommGroup N]
    [Module R N] {d : M →ₗ[R] N} {W : Submodule R M} {S : Submodule R N} (h : W.map d ⊔ S = ⊤) :
    Function.Surjective (S.mkQ ∘ₗ d ∘ₗ W.subtype) :=
  LinearMap.range_eq_top.1 <| by
    simpa [LinearMap.range_comp, map_mkQ_eq_top, sup_comm] using h

/-- If the image of a finite-dimensional `W` under `d` and `S` span the target, and `W` has the
dimension of the quotient by `S`, then `0` is the only vector of `W` that `d` sends into `S`: the
onto map `W → N ⧸ S` of `surjective_mkQ_comp_comp_subtype_of_map_sup_eq_top` is between spaces of
the same dimension, hence injective. -/
theorem eq_zero_of_map_sup_eq_top_of_finrank_eq {K V N : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [AddCommGroup N] [Module K N] {d : V →ₗ[K] N} {W : Submodule K V}
    {S : Submodule K N} [FiniteDimensional K W] (h : W.map d ⊔ S = ⊤)
    (hdim : Module.finrank K W = Module.finrank K (N ⧸ S)) {v : V} (hv : v ∈ W) (hdv : d v ∈ S) :
    v = 0 := by
  have hsurj := surjective_mkQ_comp_comp_subtype_of_map_sup_eq_top h
  have : FiniteDimensional K (N ⧸ S) := Module.Finite.of_surjective _ hsurj
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj
  have hv0 : (S.mkQ ∘ₗ d ∘ₗ W.subtype) ⟨v, hv⟩ = 0 := by
    simpa [Quotient.mk_eq_zero] using hdv
  exact congrArg Subtype.val (hinj (hv0.trans (map_zero _).symm))

/-- If the image of a finite-dimensional `W` under `d` and `S` span the target, then the vectors
of `W` that `d` sends into `S` form a subspace of dimension `dim W - dim (N ⧸ S)`: it is the kernel
of the onto map `W → N ⧸ S` of `surjective_mkQ_comp_comp_subtype_of_map_sup_eq_top`. -/
theorem finrank_inf_comap_add_finrank_quotient_of_map_sup_eq_top {K V N : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup N] [Module K N] {d : V →ₗ[K] N}
    {W : Submodule K V} {S : Submodule K N} [FiniteDimensional K W] (h : W.map d ⊔ S = ⊤) :
    Module.finrank K ↥(W ⊓ S.comap d) + Module.finrank K (N ⧸ S) = Module.finrank K W := by
  set g : W →ₗ[K] N ⧸ S := S.mkQ ∘ₗ d ∘ₗ W.subtype
  have hker : (LinearMap.ker g).map W.subtype = W ⊓ S.comap d := by
    have hkerg : LinearMap.ker g = (S.comap d).comap W.subtype := by
      ext v
      simp [g, Quotient.mk_eq_zero]
    rw [hkerg, map_comap_subtype]
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.2 (surjective_mkQ_comp_comp_subtype_of_map_sup_eq_top h), finrank_top,
    ← finrank_map_subtype_eq, hker] at hrn
  rw [← hrn, add_comm]

/-- A family `v` spanning a vector space `V` has a subfamily `v ∘ a`, with `a` injective, whose
images in the quotient `V ⧸ W` by any submodule `W` are linearly independent and span the quotient,
that is, form a basis of it. -/
theorem exists_linearIndependent_mkQ {K V : Type*} {ι : Type u} [DivisionRing K] [AddCommGroup V]
    [Module K V] (W : Submodule K V) {v : ι → V} (hv : span K (Set.range v) = ⊤) :
    ∃ (κ : Type u) (a : κ → ι), Function.Injective a ∧ LinearIndependent K (W.mkQ ∘ v ∘ a) ∧
      span K (Set.range (W.mkQ ∘ v ∘ a)) = ⊤ := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K (W.mkQ ∘ v)
  refine ⟨κ, a, ha, hli, ?_⟩
  rw [← Function.comp_assoc, hspan]
  simp [Set.range_comp, span_image, hv]

end Submodule

namespace LinearMap

/-- The quotient by the kernel of a linear map into a torsion-free module is torsion-free. -/
instance isTorsionFree_quotient_ker {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.IsTorsionFree R N] (f : M →ₗ[R] N) :
    Module.IsTorsionFree R (M ⧸ LinearMap.ker f) :=
  f.quotKerEquivRange.injective.moduleIsTorsionFree _ (map_smul _)

open Submodule

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **The normal isomorphism of a transverse linear map.** A linear map `f : M → N` whose range
spans `N` together with a submodule `W` induces an isomorphism from `M ⧸ f⁻¹(W)` onto `N ⧸ W`.
For the derivative of a map transverse to a submanifold with tangent space `W`, it identifies
the normal space of the preimage with the normal space of the submanifold. -/
noncomputable def quotientComapEquivOfSupEqTop (f : M →ₗ[R] N) (W : Submodule R N)
    (h : range f ⊔ W = ⊤) : (M ⧸ W.comap f) ≃ₗ[R] N ⧸ W :=
  LinearEquiv.ofBijective ((W.comap f).mapQ W f le_rfl)
    ⟨(mapQ_injective_iff _ _ f le_rfl).2 le_rfl, by
      intro y
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective W y
      obtain ⟨_, ⟨x, rfl⟩, z, hz, rfl⟩ := mem_sup.1 (h.symm ▸ mem_top : y ∈ range f ⊔ W)
      refine ⟨Submodule.Quotient.mk x, ?_⟩
      rw [mapQ_apply, Submodule.Quotient.eq]
      simpa using W.neg_mem hz⟩

@[simp]
theorem quotientComapEquivOfSupEqTop_mk (f : M →ₗ[R] N) (W : Submodule R N)
    (h : range f ⊔ W = ⊤) (x : M) :
    quotientComapEquivOfSupEqTop f W h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (f x) :=
  (rfl)

end LinearMap

namespace Submodule

variable {O R F V : Type*} [CommRing O] [Semiring R] [AddCommMonoid F] [Module O F] [Module R F]
  [SMul O R] [IsScalarTower O R F] [AddCommGroup V] [Module O V] {N : Submodule R F}
  {Φ : V →ₗ[O] F}

/-- A linear map vanishing at the `v` with `Φ v ∈ N` vanishes on `Φ⁻¹(N)`. -/
theorem comap_le_ker {M : Type*} [AddCommGroup M] [Module O M] {Ψ : V →ₗ[O] M}
    (hΨ : ∀ v, Φ v ∈ N → Ψ v = 0) : (N.restrictScalars O).comap Φ ≤ LinearMap.ker Ψ :=
  fun v hv ↦ LinearMap.mem_ker.2 (hΨ v (by simpa using hv))

/-- If `Φ (p • v) ∈ N` for all `v`, then `p` kills `V ⧸ Φ⁻¹(N)`. -/
theorem smul_quotient_comap_eq_zero {p : O} (hpN : ∀ v, Φ (p • v) ∈ N)
    (q : V ⧸ (N.restrictScalars O).comap Φ) : p • q = 0 := by
  obtain ⟨v, rfl⟩ := ((N.restrictScalars O).comap Φ).mkQ_surjective q
  rw [← map_smul, mkQ_apply, Quotient.mk_eq_zero]
  simpa using hpN v

end Submodule

namespace Submodule

section End

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {p : Submodule R M}

/-- Commuting endomorphisms preserving `p` induce commuting endomorphisms of `M ⧸ p`. -/
theorem commute_mapQ {f g : Module.End R M} (hf : p ≤ p.comap f) (hg : p ≤ p.comap g)
    (hfg : Commute f g) : Commute (p.mapQ p f hf) (p.mapQ p g hg) :=
  linearMap_qext _ <| LinearMap.ext fun x ↦ by
    simpa using congrArg (Quotient.mk (p := p)) (LinearMap.congr_fun hfg.eq x)

end End

/-- The endomorphism of `M ⧸ p` induced by `T - c` is the one induced by `T`, minus `c`. -/
theorem mapQ_sub_algebraMap {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {p : Submodule R M} {T : Module.End R M} (hT : p ≤ p.comap T) (c : R)
    {hc : p ≤ p.comap (T - algebraMap R (Module.End R M) c)} :
    p.mapQ p (T - algebraMap R (Module.End R M) c) hc =
      p.mapQ p T hT - algebraMap R (Module.End R (M ⧸ p)) c :=
  linearMap_qext _ <| LinearMap.ext fun x ↦ by
    simp [Module.algebraMap_end_apply, Quotient.mk_smul]

end Submodule

namespace Submodule

/-- The span of a finite family `v : ι → M` has corank at least `finrank R M - card ι`, over any
ring with rank-nullity, such as a division ring or a commutative domain. If `M` has infinite rank,
then `finrank R M = 0` and the bound is trivial. -/
theorem finrank_sub_card_le_finrank_quotient_span_range {R : Type*} {M : Type u} {ι : Type*}
    [Ring R] [HasRankNullity.{u} R] [StrongRankCondition R] [AddCommGroup M] [Module R M]
    [Fintype ι] (v : ι → M) :
    Module.finrank R M - Fintype.card ι ≤ Module.finrank R (M ⧸ span R (Set.range v)) := by
  have h := rank_quotient_add_rank (span R (Set.range v))
  rcases lt_or_ge (Module.rank R M) Cardinal.aleph0 with hM | hM
  · rw [← h, Cardinal.add_lt_aleph0_iff] at hM
    have hr : Module.finrank R (span R (Set.range v)) ≤ Fintype.card ι := finrank_range_le_card v
    rw [Module.finrank, ← h, Cardinal.toNat_add hM.1 hM.2]
    exact tsub_le_iff_right.2 (Nat.add_le_add_left hr _)
  · rw [Module.finrank, Cardinal.toNat_apply_of_aleph0_le hM, zero_tsub]
    exact Nat.zero_le _

end Submodule
