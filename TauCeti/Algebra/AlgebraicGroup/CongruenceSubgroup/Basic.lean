/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import Mathlib.RingTheory.AdicCompletion.RingHom
import TauCeti.Algebra.Coalgebra.Convolution.Points
import TauCeti.GroupTheory.GroupExtension.Quotient.Action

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
* `TauCeti.HopfAlgebra.mem_congruenceSubgroup_iff`: `x` lies in `G(R)_I` exactly when `x` and the
  identity point agree modulo `I`, that is, when `x - 1` has values in `I` in the convolution
  algebra (`mem_congruenceSubgroup_iff_toLinearMap_sub_one`);
  `mem_congruenceSubgroup_iff_of_adjoin_eq_top` checks this on a generating set of `H`.
* `TauCeti.HopfAlgebra.isMulCommutative_congruenceSubgroup`: if `I * I = ⊥`, then `G(R)_I` is
  abelian. Modulo `I * I`, convolution adds the differences from the identity (`mul_apply_sub_mem`).
* `TauCeti.HopfAlgebra.conjNormal_eq_of_mapValue_eq`: for `I * I = ⊥`, conjugation on `G(R)_I`
  depends only on the reduction of `g` modulo `I`.
* `TauCeti.HopfAlgebra.congruenceSubgroup_mono`, `congruenceSubgroup_top`,
  `congruenceSubgroup_bot`, `congruenceSubgroup_inf` and `congruenceSubgroup_iInf`: the level map
  `I ↦ G(R)_I` is monotone and preserves the top element, the bottom element and infima.
* `TauCeti.HopfAlgebra.iInf_congruenceSubgroup_pow_eq_bot`: over an `I`-adically separated ring, for
  instance a noetherian local ring with a proper ideal `I`, the congruence subgroups of the levels
  `I ^ n` intersect trivially.
* `TauCeti.HopfAlgebra.existsUnique_forall_mul_inv_mem_congruenceSubgroup`: over an `I`-adically
  complete ring, a sequence of points whose successive quotients lie in the congruence subgroups of
  the levels `I ^ N` has a unique limit.
* `TauCeti.HopfAlgebra.exists_forall_prod_inv_mul_mem_congruenceSubgroup`: over an `I`-adically
  complete ring, the infinite product `u_0 u_1 ⋯` exists if `u_n` lies in the congruence subgroup of
  level `I ^ (n + 1)`.
* `TauCeti.HopfAlgebra.congruenceSubgroup_le_comap_mapDomain` and
  `congruenceSubgroup_le_comap_mapValue`: homomorphisms of groups and compatible maps of coefficient
  rings preserve congruence subgroups.
* `TauCeti.HopfAlgebra.comap_mapValue_congruenceSubgroup`: a map of coefficient rings `ψ` pulls
  the congruence subgroup of level `J` back to that of level `ψ⁻¹(J)`.
* `TauCeti.HopfAlgebra.ker_mapValue_eq_congruenceSubgroup`: the kernel of the map of points induced
  by a map of coefficient rings `ψ` is the congruence subgroup of level `ker ψ`;
  `mapValue_eq_one_iff` is the criterion for a single point.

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
  rw [mem_congruenceSubgroup_iff_mapValue_eq_one,
    ← map_one (AlgHom.mapValue (Ideal.Quotient.mkₐ k I)), AlgHom.mapValue_quotientMk_eq_iff]
  simp only [AlgHom.convOne_apply]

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
    Function.Surjective (quotientCongruenceSubgroupHom k H I) :=
  fun y ↦ let ⟨x, hx⟩ := AlgHom.mapValue_surjective hlift y
    ⟨x, (quotientCongruenceSubgroupHom_mk I x).trans hx⟩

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
/-- **Krull intersection for congruence subgroups.** If `R` is `I`-adically separated, then the
congruence subgroups of the levels `I ^ n` intersect in the identity. This applies to a proper ideal
`I` of a noetherian local ring, by `IsHausdorff.of_isLocalRing`. For the valuation ring `O` of a
nonarchimedean local field and its maximal ideal, it is `⋂ₙ 𝒢(O)ₙ = 1`. -/
theorem iInf_congruenceSubgroup_pow_eq_bot {I : Ideal R} [hI : IsHausdorff I R] :
    ⨅ n : ℕ, congruenceSubgroup k H (I ^ n) = ⊥ := by
  have h : ⨅ n : ℕ, I ^ n = ⊥ := by simpa using hI.iInf_pow_smul
  rw [← congruenceSubgroup_iInf, h, congruenceSubgroup_bot]

/-- **Convergence of sequences of points.** Let `R` be `I`-adically complete, and let `g 0, g 1, …`
be points of `G(R)` such that `g (N + 1)` and `g N` differ by an element of the congruence subgroup
of level `I ^ N`. Then exactly one point of `G(R)` differs from every `g N` by an element of the
congruence subgroup of level `I ^ N`. For `g N` the partial products `u_N ⋯ u_1` with `u_(N + 1)` in
the congruence subgroup of level `I ^ N`, this is the infinite product `⋯ u_2 u_1`. -/
theorem existsUnique_forall_mul_inv_mem_congruenceSubgroup {I : Ideal R} [IsAdicComplete I R]
    {g : ℕ → WithConv (H →ₐ[k] R)}
    (hg : ∀ N, g (N + 1) * (g N)⁻¹ ∈ congruenceSubgroup k H (I ^ N)) :
    ∃! p : WithConv (H →ₐ[k] R), ∀ N, p * (g N)⁻¹ ∈ congruenceSubgroup k H (I ^ N) := by
  let F (N : ℕ) := AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k (I ^ N))
  have hF {N : ℕ} {a b : WithConv (H →ₐ[k] R)} :
      a * b⁻¹ ∈ congruenceSubgroup k H (I ^ N) ↔ F N a = F N b := by
    rw [mem_congruenceSubgroup_iff_mapValue_eq_one, map_mul, map_inv, mul_inv_eq_one]
  have hgF {M N : ℕ} (h : M ≤ N) : F M (g N) = F M (g M) := by
    induction N, h using Nat.le_induction with
    | base => rfl
    | succ N hMN ih =>
      exact (hF.1 (congruenceSubgroup_mono k H R (Ideal.pow_le_pow_right hMN) (hg N))).trans ih
  have hcompat {M N : ℕ} (h : M ≤ N) :
      (Ideal.Quotient.factorPow I h).comp ((F N (g N)).ofConv : H →+* R ⧸ I ^ N) =
        ((F M (g M)).ofConv : H →+* R ⧸ I ^ M) := by
    rw [← hgF h]
    ext a
    simp [F]
  have hFa (N : ℕ) (p : WithConv (H →ₐ[k] R)) (a : H) :
      (F N p).ofConv a = Ideal.Quotient.mk (I ^ N) (p.ofConv a) := by
    simp [F]
  let l : H →+* R :=
    IsAdicComplete.liftRingHom I (fun N ↦ ((F N (g N)).ofConv : H →+* R ⧸ I ^ N)) hcompat
  have hl (N : ℕ) (a : H) : Ideal.Quotient.mk (I ^ N) (l a) = (F N (g N)).ofConv a :=
    IsAdicComplete.mk_liftRingHom I _ hcompat N a
  -- `l` is a homomorphism of `k`-algebras, because it is one modulo every power of `I`
  have hlk (c : k) : l (algebraMap k H c) = algebraMap k R c :=
    congrFun (IsHausdorff.funext' I (f := fun c ↦ l (algebraMap k H c)) fun N c ↦ by
      rw [hl, AlgHom.commutes, Ideal.Quotient.mk_algebraMap]) c
  let p₀ : H →ₐ[k] R := { l with commutes' := hlk }
  -- the underlying ring homomorphism of `p₀` is `l` by definition
  have hp₀ (a : H) : p₀ a = l a := rfl
  simp only [hF]
  refine ⟨toConv p₀, fun N ↦ ?_, fun p hp ↦ ?_⟩
  · refine ofConv_injective (AlgHom.ext fun a ↦ ?_)
    rw [hFa, ofConv_toConv, hp₀, hl]
  · refine ofConv_injective (DFunLike.coe_injective (IsHausdorff.funext' I fun N a ↦ ?_))
    rw [ofConv_toConv, ← hFa, hp N, hp₀, hl]

/-- **Convergence of infinite products of points.** Let `R` be `I`-adically complete, and let `u n`
be a point of the congruence subgroup of `G(R)` of level `I ^ (n + 1)`, for every `n`. Then there is
a point of `G(R)` which agrees with every partial product `u 0 * ⋯ * u (n - 1)` up to right
multiplication by an element of the congruence subgroup of level `I ^ (n + 1)`. -/
theorem exists_forall_prod_inv_mul_mem_congruenceSubgroup {I : Ideal R} [IsAdicComplete I R]
    {u : ℕ → WithConv (H →ₐ[k] R)} (hu : ∀ n, u n ∈ congruenceSubgroup k H (I ^ (n + 1))) :
    ∃ x, ∀ n, ((List.range n).map u).prod⁻¹ * x ∈ congruenceSubgroup k H (I ^ (n + 1)) := by
  have hP (n : ℕ) : ((List.range (n + 1)).map u).prod * ((List.range n).map u).prod⁻¹ ∈
      congruenceSubgroup k H (I ^ (n + 1)) := by
    rw [List.prod_range_succ]
    exact (congruenceSubgroup_normal _).conj_mem _ (hu n) _
  obtain ⟨x, hx, -⟩ := existsUnique_forall_mul_inv_mem_congruenceSubgroup
    (g := fun n ↦ ((List.range n).map u).prod) fun n ↦
      congruenceSubgroup_mono _ _ _ (Ideal.pow_le_pow_right n.le_succ) (hP n)
  exact ⟨x, fun n ↦ (congruenceSubgroup_normal _).mem_comm
    (by simpa [mul_assoc] using mul_mem (hx (n + 1)) (hP n))⟩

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

/-- The map of points induced by a map of coefficient rings `ψ : R →ₐ[k] R'` sends a point `x` to
the identity exactly when `ψ` kills the differences `x(h) - ε(h)`. -/
theorem mapValue_eq_one_iff {R' : Type*} [CommRing R'] [Algebra k R'] (ψ : R →ₐ[k] R')
    {x : WithConv (H →ₐ[k] R)} :
    AlgHom.mapValue ψ x = 1 ↔
      ∀ h, x.ofConv h - algebraMap k R (counit h) ∈ RingHom.ker (ψ : R →+* R') := by
  rw [← MonoidHom.mem_ker, ker_mapValue_eq_congruenceSubgroup, mem_congruenceSubgroup_iff]

section MulApply

variable {k H R : Type*} [CommSemiring k] [Semiring H] [_root_.HopfAlgebra k H]
  [CommRing R] [Algebra k R] {I : Ideal R}

/-- Convolving two points of `G(R)_I` adds their displacements from the identity, up to an error
in `I * I`. -/
theorem mul_apply_sub_mem {x y : WithConv (H →ₐ[k] R)}
    (hx : x ∈ congruenceSubgroup k H I) (hy : y ∈ congruenceSubgroup k H I) (h : H) :
    (x * y).ofConv h - (x.ofConv h + y.ofConv h - algebraMap k R (counit h)) ∈ I * I := by
  rw [AlgHom.convMul_apply_sub_eq_sum x y (Coalgebra.Repr.arbitrary k h)]
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_mul (mem_congruenceSubgroup_iff.1 hx _)
    (mem_congruenceSubgroup_iff.1 hy _)

/-- For `I * I = ⊥`, the kernel of `G(R) → G(R ⧸ I)` is abelian. -/
theorem isMulCommutative_congruenceSubgroup (hI : I * I ≤ ⊥) :
    IsMulCommutative (congruenceSubgroup k H I) := by
  refine ⟨⟨fun x y ↦ Subtype.ext (WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_))⟩⟩
  have hxy := hI (mul_apply_sub_mem x.property y.property h)
  have hyx := hI (mul_apply_sub_mem y.property x.property h)
  rw [Ideal.mem_bot, sub_eq_zero] at hxy hyx
  exact hxy.trans ((congrArg (· - _) (add_comm _ _)).trans hyx.symm)

/-- If `I * I = ⊥`, then points of `G(R)` with the same reduction modulo `I` act in the same way on
`G(R)_I` by conjugation. This is the action `Subgroup.quotientConjugationAction` of the quotient by
the abelian subgroup `G(R)_I`. -/
theorem conjNormal_eq_of_mapValue_eq (hI : I * I ≤ ⊥) {g c : WithConv (H →ₐ[k] R)}
    (h : AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I) g =
      AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I) c) (x : congruenceSubgroup k H I) :
    MulAut.conjNormal g x = MulAut.conjNormal c x := by
  let _ := isMulCommutative_congruenceSubgroup (k := k) (H := H) hI
  let _ := (congruenceSubgroup k H I).quotientConjugationAction
  have hgc : (g : WithConv (H →ₐ[k] R) ⧸ congruenceSubgroup k H I) = c :=
    quotientCongruenceSubgroupHom_injective I (by simpa only [quotientCongruenceSubgroupHom_mk])
  rw [← Subgroup.quotientConjugationAction_mk_smul, hgc,
    Subgroup.quotientConjugationAction_mk_smul]

end MulApply

end HopfAlgebra

end TauCeti
