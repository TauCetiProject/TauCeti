/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Exponential.BCH
public import TauCeti.LinearAlgebra.End.LocallyNilpotent
public import TauCeti.LinearAlgebra.End.Log
import TauCeti.Algebra.Lie.BCHGroup.LocallyNilpotent
import TauCeti.Algebra.Lie.Rat

/-!
# Integrating representations of `t ^ N 𝔤_R⟦t⟧` to the congruence subgroup `K_N(R)`

Let `G` be the affine group over a commutative ring `k` with commutative coordinate Hopf algebra
`H`, let `R` be a commutative `k`-algebra which is a `ℚ`-algebra, and let `N ≥ 1`. The exponential
identifies the congruence subgroup `K_N(R)` of the positive loop group with the Lie algebra
`t ^ N 𝔤_R⟦t⟧` under its Baker–Campbell–Hausdorff product
(`TauCeti.HopfAlgebra.congruenceLoopExpMulEquiv`).

A representation `f` of the Lie algebra `t ^ N 𝔤_R⟦t⟧` on a module `V` is called *integrable* here
(`TauCeti.HopfAlgebra.IsCongruenceIntegrable`) if for each vector `v`

* all sufficiently long products of operators `f d` kill `v`, and
* `f d v = 0` for all `d` of some level `t ^ M`.

Neither the length nor `M` has to be bounded over `V`, and `t ^ N 𝔤_R⟦t⟧` is not assumed nilpotent.
Such a representation integrates to a representation of the group `K_N(R)`,
`TauCeti.HopfAlgebra.congruenceRepresentation`, in which `exp d` acts by the locally finite series
`∑ (n!)⁻¹ (f d)ⁿ`. Multiplicativity is checked on one vector at a time: a vector killed by level
`t ^ M` sees only the nilpotent quotient `t ^ N 𝔤_R⟦t⟧ ⧸ t ^ M 𝔤_R⟦t⟧`, where the exponential
turns the BCH product into the product.

The group action is locally of finite jet order: a vector killed by level `t ^ M` is fixed by
`K_M(R)`. A linear map intertwines the group actions exactly when it intertwines the Lie algebra
actions, submodules stable under the Lie algebra are stable under the group, and the actions for
different `N` are compatible. This is an action of the group of `R`-points only.

## Main definitions

* `TauCeti.HopfAlgebra.IsCongruenceIntegrable`: integrable representations of `t ^ N 𝔤_R⟦t⟧`.
* `TauCeti.HopfAlgebra.congruenceRepresentation`: the integrated representation of `K_N(R)`.

## Main results

* `TauCeti.HopfAlgebra.congruenceRepresentation_congruenceLoopExpEquiv_apply_eq_sum`: the finite
  exponential formula.
* `TauCeti.HopfAlgebra.congruenceRepresentation_apply_eq_self`: vectors killed by level `t ^ M` are
  fixed by `K_M(R)`.
* `TauCeti.HopfAlgebra.isIntertwiningMap_congruenceRepresentation_iff`: intertwining maps of the
  group and of the Lie algebra agree.
* `TauCeti.HopfAlgebra.congruenceRepresentation_inclusion`: compatibility for `N ≤ N'`.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.1.
-/

public section

open PowerSeries Finset Module.End
open scoped Nat

namespace TauCeti

namespace HopfAlgebra

open _root_.TauCeti.Bialgebra

variable {k H R S V V' : Type*} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] [CommRing R]
  [Algebra k R] [Ring S] [AddCommGroup V] [Module S V]
  [AddCommGroup V'] [Module S V'] {N : ℕ}

local notation "𝔩[" N "]" => congruenceTangent k H (Ideal.span {(X : R⟦X⟧) ^ N})
local notation "𝔮[" N ", " M "]" => 𝔩[N] ⧸ LieIdeal.comap (LieIdeal.incl 𝔩[N]) 𝔩[M]
local notation "K[" N "]" => congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧) ^ N})

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A representation `f` of the Lie algebra `t ^ N 𝔤_R⟦t⟧` is **integrable** if every vector is
killed by all sufficiently long products of operators `f d`, and by the operators `f d` for all `d`
of some level `t ^ M`. The conditions only involve the operators, so `f` is taken to be any family
of operators. -/
structure IsCongruenceIntegrable (f : 𝔩[N] → Module.End S V) : Prop where
  /-- Every vector is killed by all sufficiently long products of operators `f d`. -/
  iSup_wordKer_eq_top : ⨆ n, wordKer f n = ⊤
  /-- Every vector is killed by all tangent vectors of some level `t ^ M`. -/
  exists_forall_apply_eq_zero (v : V) :
    ∃ M : ℕ, ∀ d : 𝔩[N], (d : Derivation k H (CounitAlgebra k H R⟦X⟧)) ∈ 𝔩[M] → f d v = 0

/-- The operators of an integrable representation are locally nilpotent. -/
theorem IsCongruenceIntegrable.exists_pow_apply_eq_zero {f : 𝔩[N] → Module.End S V}
    (hf : IsCongruenceIntegrable f) (d : 𝔩[N]) (v : V) : ∃ n : ℕ, (f d ^ n) v = 0 := by
  obtain ⟨n, hn⟩ := (iSup_wordKer_eq_top_iff f).1 hf.iSup_wordKer_eq_top v
  exact ⟨n, by simpa using (mem_wordKer_iff f).1 hn _ (List.length_replicate (a := d))⟩

/-- An integrable representation of `t ^ N 𝔤_R⟦t⟧` restricts to an integrable representation of
`t ^ N' 𝔤_R⟦t⟧` for `N ≤ N'`. -/
theorem IsCongruenceIntegrable.comp_inclusion {f : 𝔩[N] → Module.End S V}
    (hf : IsCongruenceIntegrable f) {N' : ℕ} (h : N ≤ N') :
    IsCongruenceIntegrable fun d : 𝔩[N'] ↦
      f ⟨d, congruenceTangent_span_X_pow_antitone h d.property⟩ where
  iSup_wordKer_eq_top := (iSup_wordKer_eq_top_iff _).2 fun v ↦ by
    obtain ⟨n, hn⟩ := (iSup_wordKer_eq_top_iff f).1 hf.iSup_wordKer_eq_top v
    refine ⟨n, (mem_wordKer_iff _).2 fun l hl ↦ ?_⟩
    simpa [Function.comp_def] using (mem_wordKer_iff f).1 hn
      (l.map fun d : 𝔩[N'] ↦ ⟨d, congruenceTangent_span_X_pow_antitone h d.property⟩)
      (by simpa using hl)
  exists_forall_apply_eq_zero v :=
    (hf.exists_forall_apply_eq_zero v).imp fun _ hM _ hd ↦ hM _ hd

variable [Algebra ℚ R] [Algebra ℚ S] [Module ℚ V] [Module ℚ V'] [NeZero N]

/-- The exponentials of an integrable representation multiply by the BCH product. -/
theorem IsCongruenceIntegrable.locallyNilpotentExp_congruenceLoopBCH_apply
    {f : 𝔩[N] →ₗ⁅ℚ⁆ Module.End S V} (hf : IsCongruenceIntegrable f) (d e : 𝔩[N]) (v : V) :
    locallyNilpotentExp (f (congruenceLoopBCH d e)) (hf.exists_pow_apply_eq_zero _) v =
      locallyNilpotentExp (f d) (hf.exists_pow_apply_eq_zero d)
        (locallyNilpotentExp (f e) (hf.exists_pow_apply_eq_zero e) v) := by
  obtain ⟨M, hM⟩ := hf.exists_forall_apply_eq_zero v
  obtain ⟨n, hn⟩ := (iSup_wordKer_eq_top_iff f).1 hf.iSup_wordKer_eq_top v
  refine f.locallyNilpotentExp_apply_eq_of_map_eq_bch
    (LieIdeal.mkQ (LieIdeal.comap (LieIdeal.incl 𝔩[N]) 𝔩[M])).toRatLieHom hn
    (fun x hx ↦ hM x ?_) ?_ _ _ _
  · rwa [LieHom.toRatLieHom_apply, LieIdeal.mkQ_eq_zero, LieIdeal.mem_comap,
      LieIdeal.incl_apply] at hx
  · simp only [LieHom.toRatLieHom_apply, LieIdeal.mkQ_apply, mk_congruenceLoopBCH]

/-- **The integrated representation.** An integrable representation `f` of the Lie algebra
`t ^ N 𝔤_R⟦t⟧`, `N ≠ 0`, integrates to a representation of the congruence subgroup `K_N(R)`: a loop
acts by the exponential of the operator of its logarithm. -/
noncomputable def congruenceRepresentation (f : 𝔩[N] →ₗ⁅ℚ⁆ Module.End S V)
    (hf : IsCongruenceIntegrable f) : Representation S K[N] V :=
  MonoidHom.comp
    { toFun a := (locallyNilpotentExp (f a.log) (hf.exists_pow_apply_eq_zero _)).toLinearMap
      map_one' := LinearMap.ext fun v ↦ by
        simp only [CongruenceBCHGroup.log_one, map_zero, locallyNilpotentExp_zero,
          LinearEquiv.refl_toLinearMap, LinearMap.id_apply, _root_.one_apply_eq_self]
      map_mul' a b := LinearMap.ext fun v ↦ by
        simpa only [CongruenceBCHGroup.log_mul, _root_.mul_apply_eq_comp,
          LinearEquiv.coe_toLinearMap] using
          hf.locallyNilpotentExp_congruenceLoopBCH_apply a.log b.log v }
    (congruenceLoopExpMulEquiv k H R N).symm.toMonoidHom

variable {f : congruenceTangent k H (Ideal.span {(X : R⟦X⟧) ^ N}) →ₗ⁅ℚ⁆ Module.End S V}
  (hf : IsCongruenceIntegrable f)

/-- A loop acts by the exponential of the operator of its logarithm. -/
theorem congruenceRepresentation_apply (g : K[N]) :
    congruenceRepresentation f hf g =
      (locallyNilpotentExp (f ((congruenceLoopExpEquiv k H R (NeZero.ne N)).symm g))
        (hf.exists_pow_apply_eq_zero _)).toLinearMap := by
  simp only [congruenceRepresentation, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, MonoidHom.coe_mk, OneHom.coe_mk, congruenceLoopExpMulEquiv_symm_apply,
    CongruenceBCHGroup.log_exp]

/-- **The exponential formula.** The loop `exp d` acts by the exponential of `f d`. -/
@[simp]
theorem congruenceRepresentation_congruenceLoopExpEquiv (d : 𝔩[N]) :
    congruenceRepresentation f hf (congruenceLoopExpEquiv k H R (NeZero.ne N) d) =
      (locallyNilpotentExp (f d) (hf.exists_pow_apply_eq_zero d)).toLinearMap := by
  rw [congruenceRepresentation_apply]
  simp only [Equiv.symm_apply_apply]

/-- **The finite exponential formula.** If `(f d) ^ n` kills `v`, the loop `exp d` sends `v` to
`∑_{i < n} (i!)⁻¹ (f d) ^ i v`. -/
theorem congruenceRepresentation_congruenceLoopExpEquiv_apply_eq_sum (d : 𝔩[N]) {v : V} {n : ℕ}
    (hn : (f d ^ n) v = 0) :
    congruenceRepresentation f hf (congruenceLoopExpEquiv k H R (NeZero.ne N) d) v =
      ∑ i ∈ range n, (i ! : ℚ)⁻¹ • (f d ^ i) v := by
  rw [congruenceRepresentation_congruenceLoopExpEquiv, LinearEquiv.coe_toLinearMap,
    locallyNilpotentExp_apply_eq_sum _ _ hn]

/-- The Lie algebra action is recovered from the group action: `f d` is the logarithm of the
operator of `exp d`. -/
theorem locallyUnipotentLog_congruenceRepresentation (d : 𝔩[N])
    (h : ∀ v, ∃ n : ℕ, ((congruenceRepresentation f hf
      (congruenceLoopExpEquiv k H R (NeZero.ne N) d) - 1) ^ n) v = 0) :
    locallyUnipotentLog (congruenceRepresentation f hf
      (congruenceLoopExpEquiv k H R (NeZero.ne N) d)) h = f d := by
  simp only [congruenceRepresentation_congruenceLoopExpEquiv,
    locallyUnipotentLog_locallyNilpotentExp]

/-- **Finite jets.** A vector killed by the tangent vectors of level `t ^ M` is fixed by the loops
congruent to `1` modulo `t ^ M`. -/
theorem congruenceRepresentation_apply_eq_self {M : ℕ} {v : V}
    (hv : ∀ d : 𝔩[N], (d : Derivation k H (CounitAlgebra k H R⟦X⟧)) ∈ 𝔩[M] → f d v = 0)
    {g : K[N]} (hg : (g : WithConv (H →ₐ[k] R⟦X⟧)) ∈ K[M]) :
    congruenceRepresentation f hf g v = v := by
  obtain ⟨d, rfl⟩ := (congruenceLoopExpEquiv k H R (NeZero.ne N)).surjective g
  rw [congruenceLoopExpEquiv_mem_congruenceSubgroup_iff] at hg
  rw [congruenceRepresentation_congruenceLoopExpEquiv_apply_eq_sum hf d (n := 1)
    (by rw [pow_one, hv d hg])]
  simp

/-- Every vector of the integrated representation is fixed by the loops congruent to `1` modulo some
power of `t`. -/
theorem exists_forall_congruenceRepresentation_apply_eq_self (v : V) :
    ∃ M : ℕ, ∀ g : K[N], (g : WithConv (H →ₐ[k] R⟦X⟧)) ∈ K[M] →
      congruenceRepresentation f hf g v = v :=
  (hf.exists_forall_apply_eq_zero v).imp fun _ hM _ hg ↦
    congruenceRepresentation_apply_eq_self hf hM hg

/-- An `S`-submodule stable under the Lie algebra is stable under the group. -/
theorem congruenceRepresentation_apply_mem {W : Submodule S V} (hW : ∀ d, ∀ w ∈ W, f d w ∈ W)
    (g : K[N]) {w : V} (hw : w ∈ W) : congruenceRepresentation f hf g w ∈ W := by
  obtain ⟨d, rfl⟩ := (congruenceLoopExpEquiv k H R (NeZero.ne N)).surjective g
  obtain ⟨n, hn⟩ := hf.exists_pow_apply_eq_zero d w
  rw [congruenceRepresentation_congruenceLoopExpEquiv_apply_eq_sum hf d hn]
  refine W.sum_mem fun i _ ↦ ?_
  rw [← algebraMap_smul S (i ! : ℚ)⁻¹ ((f d ^ i) w)]
  exact W.smul_mem _ (pow_apply_mem_of_forall_mem i (hW d) w hw)

/-- **Intertwining maps.** A linear map commutes with the actions of the group `K_N(R)` exactly when
it commutes with the actions of the Lie algebra `t ^ N 𝔤_R⟦t⟧`. -/
theorem isIntertwiningMap_congruenceRepresentation_iff {f' : 𝔩[N] →ₗ⁅ℚ⁆ Module.End S V'}
    (hf' : IsCongruenceIntegrable f') (T : V →ₗ[S] V') :
    Representation.IsIntertwiningMap (congruenceRepresentation f hf)
        (congruenceRepresentation f' hf') T ↔ ∀ d v, T (f d v) = f' d (T v) := by
  refine ⟨fun h d v ↦ ?_, fun h ↦ ⟨fun g v ↦ ?_⟩⟩
  · have hu := exists_pow_locallyNilpotentExp_sub_one_apply_eq_zero (f d)
      (hf.exists_pow_apply_eq_zero d)
    have hu' := exists_pow_locallyNilpotentExp_sub_one_apply_eq_zero (f' d)
      (hf'.exists_pow_apply_eq_zero d)
    have hlog := map_locallyUnipotentLog _ hu hu' T (fun w ↦ by
      simpa only [congruenceRepresentation_congruenceLoopExpEquiv] using
        h.isIntertwining (congruenceLoopExpEquiv k H R (NeZero.ne N) d) w) v
    simpa only [locallyUnipotentLog_locallyNilpotentExp] using hlog
  · rw [congruenceRepresentation_apply, congruenceRepresentation_apply]
    exact map_locallyNilpotentExp _ _ _ T (h _) v

/-- **Compatibility in `N`.** For `N ≤ N'`, the integral of the restriction of `f` to
`t ^ N' 𝔤_R⟦t⟧` is the restriction of the integral of `f` to `K_N'(R)`. -/
theorem congruenceRepresentation_inclusion {N' : ℕ} [NeZero N'] (h : N ≤ N')
    {f' : 𝔩[N'] →ₗ⁅ℚ⁆ Module.End S V} (hf' : IsCongruenceIntegrable f')
    (hff' : ∀ d : 𝔩[N'], f' d = f ⟨d, congruenceTangent_span_X_pow_antitone h d.property⟩)
    (g : K[N']) :
    congruenceRepresentation f hf
        (Subgroup.inclusion (congruenceSubgroup_span_X_pow_antitone k H R h) g) =
      congruenceRepresentation f' hf' g := by
  obtain ⟨d, rfl⟩ := (congruenceLoopExpEquiv k H R (NeZero.ne N')).surjective g
  have hd : Subgroup.inclusion (congruenceSubgroup_span_X_pow_antitone k H R h)
      (congruenceLoopExpEquiv k H R (NeZero.ne N') d) =
        congruenceLoopExpEquiv k H R (NeZero.ne N)
          ⟨d, congruenceTangent_span_X_pow_antitone h d.property⟩ :=
    Subtype.ext (congruenceLoopExpEquiv_apply_of_le (NeZero.ne N) h d)
  simp only [hd, congruenceRepresentation_congruenceLoopExpEquiv, hff']

end HopfAlgebra

end TauCeti
