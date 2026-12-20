/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Filtration
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map

/-!
# Principal congruence subgroups of the points of a Hopf algebra

Let `H` be a Hopf algebra over `k`, not necessarily commutative. The convolution groups
`G(R) = WithConv (H →ₐ[k] R)`, for commutative `k`-algebras `R`, form a group-valued functor `G`
of `R`; when `H` is commutative, `G(R)` is the group of `R`-points of the affine group scheme
`Spec H`. For an ideal `I` of `R`, the **principal congruence subgroup** of level `I` is the kernel

  `G(R)_I = ker (G(R) → G(R ⧸ I))`

of reduction modulo `I`. When `H` is commutative and `R = k = O` is the valuation ring of a
nonarchimedean local field with maximal ideal `m` and `I = m ^ n`, these are the congruence
subgroups `𝒢(O)ₙ` of the integral model `𝒢 = Spec H`, the level subgroups of the smooth
representation theory of `p`-adic groups.

## Main declarations

* `TauCeti.HopfAlgebra.congruenceSubgroup k H I`: the kernel of reduction modulo `I`, a normal
  subgroup of `WithConv (H →ₐ[k] R)`.
* `TauCeti.HopfAlgebra.quotientCongruenceSubgroupHom`: the injective homomorphism
  `G(R) / G(R)_I → G(R ⧸ I)`, an isomorphism `quotientCongruenceSubgroupEquiv` when points lift
  along `R → R ⧸ I`.
* `Ideal.toQuotientCongruenceSubgroup`: a homomorphism `Γ →* G(R ⧸ I)` whose values lift to `G(R)`,
  read in `G(R) / G(R)_I`. All values lift if `TauCeti.HopfAlgebra.range_mapValue_mkₐ_eq_top`
  applies.
* `TauCeti.HopfAlgebra.mem_congruenceSubgroup_iff`: `x` lies in `G(R)_I` exactly when `x` and the
  identity point agree modulo `I`, that is, when `x - 1` has values in `I` in the convolution
  algebra (`mem_congruenceSubgroup_iff_toLinearMap_sub_one`);
  `mem_congruenceSubgroup_iff_of_adjoin_eq_top` checks this on a generating set of `H`.
* `TauCeti.HopfAlgebra.congruenceSubgroup_mono`, `congruenceSubgroup_top`,
  `congruenceSubgroup_bot`, `congruenceSubgroup_inf` and `congruenceSubgroup_iInf`: the level map
  `I ↦ G(R)_I` is monotone and preserves the top element, the bottom element and infima.
* `TauCeti.HopfAlgebra.iInf_congruenceSubgroup_pow_eq_bot`: over a noetherian local ring, the
  congruence subgroups of the levels `I ^ n` for a proper ideal `I` intersect trivially.
* `TauCeti.HopfAlgebra.congruenceSubgroup_le_comap_mapDomain` and
  `congruenceSubgroup_le_comap_mapValue`: homomorphisms of groups and compatible maps of coefficient
  rings preserve congruence subgroups.
* `TauCeti.HopfAlgebra.comap_mapValue_congruenceSubgroup`: a map of coefficient rings `ψ` pulls
  the congruence subgroup of level `J` back to that of level `ψ⁻¹(J)`.
* `TauCeti.HopfAlgebra.ker_mapValue_eq_congruenceSubgroup`: the kernel of the map of points induced
  by a map of coefficient rings `ψ` is the congruence subgroup of level `ker ψ`.

## References

* V. Platonov, A. Rapinchuk, I. Rapinchuk, *Algebraic groups and number theory*, vol. 1,
  2nd ed. (2023), §3.1, p. 126, and §3.3, (3.15), p. 160.
-/

public section

open Coalgebra WithConv

namespace TauCeti

namespace HopfAlgebra

variable {k H R : Type*} [CommSemiring k] [Semiring H] [_root_.HopfAlgebra k H]
  [CommRing R] [Algebra k R]

variable (k H) in
/-- The principal congruence subgroup of level `I` in the group of `R`-points of a Hopf algebra
`H`: the kernel of the reduction map `G(R) → G(R ⧸ I)` induced by the quotient map `R → R ⧸ I`. -/
noncomputable def congruenceSubgroup (I : Ideal R) : Subgroup (WithConv (H →ₐ[k] R)) :=
  (AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I)).ker

/-- A point lies in the congruence subgroup of level `I` exactly when it reduces to the identity
modulo `I`. -/
theorem mem_congruenceSubgroup_iff_mapValue_eq_one {I : Ideal R} {x : WithConv (H →ₐ[k] R)} :
    x ∈ congruenceSubgroup k H I ↔ AlgHom.mapValue (Ideal.Quotient.mkₐ k I) x = 1 :=
  MonoidHom.mem_ker

/-- A point `x` lies in the congruence subgroup of level `I` exactly when it agrees with the
identity point `algebraMap k R ∘ ε` modulo `I`. -/
theorem mem_congruenceSubgroup_iff {I : Ideal R} {x : WithConv (H →ₐ[k] R)} :
    x ∈ congruenceSubgroup k H I ↔ ∀ h, x.ofConv h - algebraMap k R (counit h) ∈ I := by
  rw [mem_congruenceSubgroup_iff_mapValue_eq_one, AlgHom.mapValue_apply, WithConv.ext_iff,
    ofConv_toConv, AlgHom.ext_iff]
  refine forall_congr' fun h ↦ ?_
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.convOne_apply,
    ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]

/-- A point `x` lies in the congruence subgroup of level `I` exactly when `x - 1`, computed in the
convolution algebra of linear maps `H → R`, has values in `I`. -/
theorem mem_congruenceSubgroup_iff_toLinearMap_sub_one {I : Ideal R} {x : WithConv (H →ₐ[k] R)} :
    x ∈ congruenceSubgroup k H I ↔ ∀ h, (toConv x.ofConv.toLinearMap - 1).ofConv h ∈ I := by
  simp [mem_congruenceSubgroup_iff]

/-- Membership in a congruence subgroup can be tested on a set of algebra generators of `H`. -/
theorem mem_congruenceSubgroup_iff_of_adjoin_eq_top {s : Set H} (hs : Algebra.adjoin k s = ⊤)
    {I : Ideal R} {x : WithConv (H →ₐ[k] R)} :
    x ∈ congruenceSubgroup k H I ↔ ∀ h ∈ s, x.ofConv h - algebraMap k R (counit h) ∈ I := by
  refine ⟨fun hx h _ ↦ mem_congruenceSubgroup_iff.1 hx h, fun hx ↦ ?_⟩
  rw [mem_congruenceSubgroup_iff_mapValue_eq_one, AlgHom.mapValue_apply, WithConv.ext_iff,
    ofConv_toConv]
  refine AlgHom.ext_of_adjoin_eq_top hs fun h hh ↦ ?_
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.convOne_apply,
    ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
  exact hx h hh

/-- Congruence subgroups are normal: they are kernels of group homomorphisms. -/
instance congruenceSubgroup_normal (I : Ideal R) : (congruenceSubgroup k H I).Normal :=
  MonoidHom.normal_ker _

variable (k H) in
/-- **Reduction modulo `I` on the quotient by the congruence subgroup**: the injective group
homomorphism `G(R) / G(R)_I → G(R ⧸ I)` induced by reduction of points modulo `I`. -/
noncomputable def quotientCongruenceSubgroupHom (I : Ideal R) :
    WithConv (H →ₐ[k] R) ⧸ congruenceSubgroup k H I →* WithConv (H →ₐ[k] R ⧸ I) :=
  QuotientGroup.kerLift _

/-- The class of a point `x` is sent to the reduction of `x` modulo `I`. -/
@[simp]
theorem quotientCongruenceSubgroupHom_mk (I : Ideal R) (x : WithConv (H →ₐ[k] R)) :
    quotientCongruenceSubgroupHom k H I x = AlgHom.mapValue (Ideal.Quotient.mkₐ k I) x :=
  QuotientGroup.kerLift_mk _ x

/-- Two points with the same reduction modulo `I` differ by an element of `G(R)_I`. -/
theorem quotientCongruenceSubgroupHom_injective (I : Ideal R) :
    Function.Injective (quotientCongruenceSubgroupHom k H I) :=
  QuotientGroup.kerLift_injective _

/-- Reduction modulo `I` is onto `G(R ⧸ I)` when every point of `G(R ⧸ I)` lifts to `G(R)`. -/
theorem quotientCongruenceSubgroupHom_surjective {I : Ideal R}
    (hlift : Function.Surjective
      ((Ideal.Quotient.mkₐ k I).comp : (H →ₐ[k] R) → H →ₐ[k] R ⧸ I)) :
    Function.Surjective (quotientCongruenceSubgroupHom k H I) := by
  intro y
  obtain ⟨x, hx⟩ := hlift y.ofConv
  refine ⟨toConv x, ?_⟩
  rw [quotientCongruenceSubgroupHom_mk, AlgHom.mapValue_apply, ofConv_toConv, hx, toConv_ofConv]

variable (k H) in
/-- **The quotient by a congruence subgroup.** If every point of `G(R ⧸ I)` lifts to `G(R)`, for
instance when `H` is formally smooth and `R` is `I`-adically complete
(`Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete`), reduction modulo `I` identifies
`G(R) / G(R)_I` with `G(R ⧸ I)`. -/
noncomputable def quotientCongruenceSubgroupEquiv (I : Ideal R)
    (hlift : Function.Surjective
      ((Ideal.Quotient.mkₐ k I).comp : (H →ₐ[k] R) → H →ₐ[k] R ⧸ I)) :
    WithConv (H →ₐ[k] R) ⧸ congruenceSubgroup k H I ≃* WithConv (H →ₐ[k] R ⧸ I) :=
  MulEquiv.ofBijective (quotientCongruenceSubgroupHom k H I)
    ⟨quotientCongruenceSubgroupHom_injective I, quotientCongruenceSubgroupHom_surjective hlift⟩

/-- The isomorphism `quotientCongruenceSubgroupEquiv` sends the class of a point `x` to the
reduction of `x` modulo `I`. -/
@[simp]
theorem quotientCongruenceSubgroupEquiv_mk (I : Ideal R)
    (hlift : Function.Surjective
      ((Ideal.Quotient.mkₐ k I).comp : (H →ₐ[k] R) → H →ₐ[k] R ⧸ I))
    (x : WithConv (H →ₐ[k] R)) :
    quotientCongruenceSubgroupEquiv k H I hlift x = AlgHom.mapValue (Ideal.Quotient.mkₐ k I) x :=
  quotientCongruenceSubgroupHom_mk I x

/-- Reduction of points modulo `I` is surjective if each `k`-algebra homomorphism `H → R ⧸ I` lifts
to `R`. -/
theorem range_mapValue_mkₐ_eq_top {I : Ideal R}
    (hlift : Function.Surjective
      ((Ideal.Quotient.mkₐ k I).comp : (H →ₐ[k] R) → H →ₐ[k] R ⧸ I)) :
    (AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I)).range = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun y ↦ ?_
  obtain ⟨x, hx⟩ := hlift y.ofConv
  exact ⟨toConv x, by rw [AlgHom.mapValue_apply, ofConv_toConv, hx, toConv_ofConv]⟩

section Lift

variable {Γ : Type*} [Monoid Γ] (I : Ideal R) (φ : Γ →* WithConv (H →ₐ[k] R ⧸ I))
  (hφ : ∀ γ, φ γ ∈ (AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I)).range)

/-- A homomorphism `φ : Γ →* G(R ⧸ I)` whose values lift to `G(R)`, read in `G(R) / G(R)_I`. -/
noncomputable def _root_.Ideal.toQuotientCongruenceSubgroup :
    Γ →* WithConv (H →ₐ[k] R) ⧸ congruenceSubgroup k H I :=
  (QuotientGroup.quotientKerEquivRange (AlgHom.mapValue (H := H)
    (Ideal.Quotient.mkₐ k I))).symm.toMonoidHom.comp (φ.codRestrict _ hφ)

/-- The reduction of the value of `Ideal.toQuotientCongruenceSubgroup` at `γ` is `φ γ`. -/
@[simp]
theorem _root_.Ideal.quotientCongruenceSubgroupHom_toQuotientCongruenceSubgroup (γ : Γ) :
    quotientCongruenceSubgroupHom k H I (I.toQuotientCongruenceSubgroup φ hφ γ) = φ γ := by
  obtain ⟨x, hx⟩ := hφ γ
  have h : I.toQuotientCongruenceSubgroup φ hφ γ = x :=
    (QuotientGroup.quotientKerEquivRange _).symm_apply_eq.2 (Subtype.ext hx.symm)
  rw [h, quotientCongruenceSubgroupHom_mk, hx]

/-- The class of a point `x` of `G(R)` is the value at `γ` exactly when `x` lies over `φ γ`. -/
theorem _root_.Ideal.toQuotientCongruenceSubgroup_eq_mk_iff {γ : Γ} {x : WithConv (H →ₐ[k] R)} :
    I.toQuotientCongruenceSubgroup φ hφ γ = x ↔
      AlgHom.mapValue (Ideal.Quotient.mkₐ k I) x = φ γ := by
  rw [← (quotientCongruenceSubgroupHom_injective I).eq_iff,
    Ideal.quotientCongruenceSubgroupHom_toQuotientCongruenceSubgroup,
    quotientCongruenceSubgroupHom_mk, eq_comm]

end Lift

variable (k H R)

/-- The congruence subgroup grows with its level: `I ≤ J` implies `G(R)_I ≤ G(R)_J`. In
particular the subgroups of the levels `I ^ n` decrease with `n`. -/
theorem congruenceSubgroup_mono : Monotone (congruenceSubgroup k H (R := R)) :=
  fun _ _ hIJ _ hx ↦ mem_congruenceSubgroup_iff.2 fun h ↦ hIJ (mem_congruenceSubgroup_iff.1 hx h)

/-- The congruence subgroup of level `⊤` is the whole group of points. -/
@[simp]
theorem congruenceSubgroup_top : congruenceSubgroup k H (⊤ : Ideal R) = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_congruenceSubgroup_iff.2 fun _ ↦ Submodule.mem_top

/-- The congruence subgroup of level `⊥` is trivial: reduction modulo the zero ideal is
injective. -/
@[simp]
theorem congruenceSubgroup_bot : congruenceSubgroup k H (⊥ : Ideal R) = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ Subgroup.mem_bot.2 ?_
  refine ofConv_injective (AlgHom.ext fun h ↦ ?_)
  rw [← sub_eq_zero, ← Ideal.mem_bot]
  simpa only [AlgHom.convOne_apply] using mem_congruenceSubgroup_iff.1 hx h

variable {k H R}

/-- The congruence subgroup of an intersection of two levels is the intersection of the
congruence subgroups. -/
@[simp]
theorem congruenceSubgroup_inf (I J : Ideal R) :
    congruenceSubgroup k H (I ⊓ J) = congruenceSubgroup k H I ⊓ congruenceSubgroup k H J := by
  ext x
  simp only [Subgroup.mem_inf, mem_congruenceSubgroup_iff, Submodule.mem_inf, forall_and]

/-- The congruence subgroup of an intersection of levels is the intersection of the congruence
subgroups. -/
@[simp]
theorem congruenceSubgroup_iInf {ι : Sort*} (I : ι → Ideal R) :
    congruenceSubgroup k H (⨅ i, I i) = ⨅ i, congruenceSubgroup k H (I i) := by
  ext x
  simp only [Subgroup.mem_iInf, mem_congruenceSubgroup_iff, Submodule.mem_iInf]
  exact forall_comm

variable (k H) in
/-- **Krull intersection for congruence subgroups.** Over a noetherian local ring `R`, the
congruence subgroups of the levels `I ^ n` of a proper ideal `I` intersect in the identity. For
the valuation ring `O` of a nonarchimedean local field and its maximal ideal, this is
`⋂ₙ 𝒢(O)ₙ = 1`. -/
theorem iInf_congruenceSubgroup_pow_eq_bot [IsNoetherianRing R] [IsLocalRing R] {I : Ideal R}
    (hI : I ≠ ⊤) : ⨅ n : ℕ, congruenceSubgroup k H (I ^ n) = ⊥ := by
  rw [← congruenceSubgroup_iInf, Ideal.iInf_pow_eq_bot_of_isLocalRing I hI,
    congruenceSubgroup_bot]

/-- A homomorphism of affine groups preserves congruence subgroups: pre-composition with a
bialgebra map `φ : H₁ →ₐc[k] H₂` carries the congruence subgroup of `H₂` of level `I` into that
of `H₁`. -/
theorem congruenceSubgroup_le_comap_mapDomain {H₁ H₂ : Type*} [Semiring H₁]
    [_root_.HopfAlgebra k H₁] [Semiring H₂] [_root_.HopfAlgebra k H₂] (φ : H₁ →ₐc[k] H₂)
    (I : Ideal R) :
    congruenceSubgroup k H₂ I ≤ (congruenceSubgroup k H₁ I).comap (BialgHom.mapDomain φ) := by
  intro x hx
  rw [Subgroup.mem_comap, mem_congruenceSubgroup_iff_mapValue_eq_one,
    ← MonoidHom.comp_apply, ← BialgHom.mapValue_mapDomain, MonoidHom.comp_apply,
    mem_congruenceSubgroup_iff_mapValue_eq_one.1 hx, map_one]

/-- A map of coefficient rings `ψ : R →ₐ[k] R'` carrying `I` into `J` carries the congruence
subgroup of level `I` into the congruence subgroup of level `J`. -/
theorem congruenceSubgroup_le_comap_mapValue {R' : Type*} [CommRing R'] [Algebra k R']
    (ψ : R →ₐ[k] R') {I : Ideal R} {J : Ideal R'} (hIJ : I ≤ J.comap ψ) :
    congruenceSubgroup k H I ≤ (congruenceSubgroup k H J).comap (AlgHom.mapValue ψ) := by
  intro x hx
  rw [Subgroup.mem_comap, mem_congruenceSubgroup_iff]
  intro h
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, ← AlgHom.commutes ψ, ← map_sub]
  exact hIJ (mem_congruenceSubgroup_iff.1 hx h)

/-- A map of coefficient rings `ψ : R →ₐ[k] R'` pulls the congruence subgroup of level `J` back to
the congruence subgroup of level `ψ⁻¹(J)`. -/
theorem comap_mapValue_congruenceSubgroup {R' : Type*} [CommRing R'] [Algebra k R']
    (ψ : R →ₐ[k] R') (J : Ideal R') :
    (congruenceSubgroup k H J).comap (AlgHom.mapValue ψ) = congruenceSubgroup k H (J.comap ψ) := by
  ext x
  simp only [Subgroup.mem_comap, mem_congruenceSubgroup_iff, Ideal.mem_comap, RingHom.coe_coe,
    map_sub, AlgHom.commutes, AlgHom.mapValue_apply, AlgHom.comp_apply]

/-- The kernel of the map of points induced by a map of coefficient rings `ψ : R →ₐ[k] R'` is the
congruence subgroup of level `ker ψ`. -/
theorem ker_mapValue_eq_congruenceSubgroup {R' : Type*} [CommRing R'] [Algebra k R']
    (ψ : R →ₐ[k] R') :
    (AlgHom.mapValue (H := H) ψ).ker = congruenceSubgroup k H (RingHom.ker (ψ : R →+* R')) := by
  ext x
  rw [MonoidHom.mem_ker, mem_congruenceSubgroup_iff, AlgHom.mapValue_apply,
    ← WithConv.ofConv_injective.eq_iff, ofConv_toConv, AlgHom.ext_iff]
  refine forall_congr' fun h ↦ ?_
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, AlgHom.comp_apply, AlgHom.convOne_apply,
    RingHom.coe_coe, AlgHom.commutes]

end HopfAlgebra

end TauCeti
