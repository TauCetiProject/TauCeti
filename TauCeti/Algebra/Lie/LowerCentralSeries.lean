/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# Lower-central weights

Write `C k = LieModule.lowerCentralSeries R L L k`, so `C 0 = L` and `C 1 = [L,L]`.
The bracket satisfies `[C m, C n] ≤ C (m + n + 1)`. Thus a vector in `C (w - 1)` has
lower-central weight at least `w`, and brackets add these positive weights.

For a Lie module `M`, a submodule contains the `(k + 1)`-st lower central term of `M` as soon as it
contains every bracket `⁅x, m⁆` with `m` in the `k`-th term
(`TauCeti.toSubmodule_lowerCentralSeries_succ_le`). The lower central series of a Lie ideal on a
submodule is computed in the ambient module by `LieIdeal.map_incl_lcs`.

Let `H` be a subalgebra of `L` whose adjoint action on `L` is nilpotent. Then `H` is a nilpotent Lie
algebra (`LieSubalgebra.lieRing_isNilpotent_of_lieModule_isNilpotent`). For an `L`-module `V` the
single terms `Hⁿ V` are only `H`-submodules, but their intersection is an `L`-submodule,
`LieSubalgebra.iInfLowerCentralSeries`. The reason is that an element of `L` killed by `j`
successive brackets with `H` maps `Hᵏ⁺ʲ V` to `Hᵏ V`
(`LieSubalgebra.lie_mem_lowerCentralSeries_of_mem_ucs`). For an irreducible `V` with `H V ≠ V` the
intersection is zero (`LieSubalgebra.iInf_lowerCentralSeries_eq_bot_of_isIrreducible`).

If `⁅x, y⁆` commutes with `x` and `y`, then it commutes with the whole span of `x`, `y` and
`⁅x, y⁆`, and the bracket of two elements of that span
is a multiple of `⁅x, y⁆` (`TauCeti.lie_lie_eq_zero_of_mem_span` and
`TauCeti.lie_mem_span_singleton_of_mem_span`). The quotient `L ⧸ C k` is nilpotent of class at most
`k`, and a Lie homomorphism into a Lie algebra whose `k`-th lower central term vanishes kills `C k`.
These are the facts used to evaluate universal elements of free nilpotent Lie algebras in a
nilpotent Lie algebra. Every quotient of a nilpotent Lie algebra is nilpotent. Once a term of the
lower central series vanishes, so do all later ones (`LieModule.lowerCentralSeries_eq_bot_of_le`);
for a nilpotent module the series vanishes at its nilpotency length
(`LieModule.lowerCentralSeries_nilpotencyLength_eq_bot`).

## References

* N. Jacobson, *Lie Algebras*, Interscience (1962), Chapters II and V, for the lower central
  series, nilpotent Lie algebras and universal enveloping algebras.
-/

public section

namespace TauCeti

open LieModule Module

section Bracket

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Brackets add lower-central weights. The zero-indexed convention `C 0 = L` accounts for
the extra `1` in the index on the right. -/
theorem lie_lowerCentralSeries_le (M : Type*) [AddCommGroup M] [Module R M]
    [LieRingModule L M] (m n : ℕ) :
    ⁅lowerCentralSeries R L L m, lowerCentralSeries R L M n⁆ ≤
      lowerCentralSeries R L M (m + n + 1) := by
  induction m generalizing n with
  | zero => simp [lowerCentralSeries_succ]
  | succ m ih =>
    rw [LieSubmodule.lie_le_iff]
    intro x hx y hy
    rw [lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    -- The scalar is generalized, as `M` is not assumed to be a module over `R` compatible with `L`.
    suffices ∀ r : R, ⁅r • x, y⁆ ∈ lowerCentralSeries R L M (m + 1 + n + 1) by
      simpa using this 1
    refine Submodule.span_induction (p := fun x _ ↦
      ∀ r : R, ⁅r • x, y⁆ ∈ lowerCentralSeries R L M (m + 1 + n + 1)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a₀, -, b, hb, rfl⟩ r
      rw [← smul_lie]
      generalize r • a₀ = a
      rw [lie_lie]
      apply (lowerCentralSeries R L M _).sub_mem
      · have hby := ih n (LieSubmodule.lie_mem_lie hb hy)
        have ha : ⁅a, ⁅b, y⁆⁆ ∈ lowerCentralSeries R L M ((m + n + 1) + 1) := by
          rw [lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie trivial hby
        simpa only [LieSubmodule.mem_toSubmodule, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using ha
      · have hay : ⁅a, y⁆ ∈ lowerCentralSeries R L M (n + 1) := by
          rw [lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie trivial hy
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih (n + 1) (LieSubmodule.lie_mem_lie hb hay)
    · simp
    · intro a b _ _ ha hb r
      simpa [smul_add, add_lie] using (lowerCentralSeries R L M _).add_mem (ha r) (hb r)
    · intro s a _ ha r
      simpa [smul_smul] using ha (r * s)

/-- A submodule contains the `(k + 1)`-st lower central term as soon as it contains every bracket
`⁅x, m⁆` with `m` in the `k`-th term. -/
theorem toSubmodule_lowerCentralSeries_succ_le {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] {N : Submodule R M} {k : ℕ}
    (h : ∀ (x : L), ∀ m ∈ lowerCentralSeries R L M k, ⁅x, m⁆ ∈ N) :
    (lowerCentralSeries R L M (k + 1)).toSubmodule ≤ N := by
  rw [lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
  rintro _ ⟨x, -, m, hm, rfl⟩
  exact h x m hm

end Bracket

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] in
/-- A linear map that intertwines each action operator with another one preserves
each term of the lower central series of the module. -/
theorem _root_.LieModule.lowerCentralSeries_le_comap (L : Type*) [LieRing L]
    [LieAlgebra K L] [LieRingModule L V] [LieModule K L V]
    (g : Module.End K V)
    (hg : ∀ x : L, ∃ y : L, ∀ v, g ⁅x, v⁆ = ⁅y, g v⁆) (k : ℕ) :
    (lowerCentralSeries K L V k).toSubmodule ≤
      (lowerCentralSeries K L V k).toSubmodule.comap g := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply TauCeti.toSubmodule_lowerCentralSeries_succ_le
    intro x v hv
    obtain ⟨y, he⟩ := hg x
    rw [Submodule.mem_comap, he, LieSubmodule.mem_toSubmodule, lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y)
      (ih hv)

/-- The term `Iⁿ M` of the lower central series of a Lie ideal `I` on a module `M` is obtained from
`M` by `n` successive brackets with `I`. -/
theorem _root_.LieIdeal.lcs_eq_iterate_lie {R L M : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] (I : LieIdeal R L) (n : ℕ) :
    I.lcs M n = (fun P ↦ ⁅I, P⁆)^[n] ⊤ := by
  induction n with
  | zero => rw [LieIdeal.lcs_zero, Function.iterate_zero_apply]
  | succ n ih => rw [LieIdeal.lcs_succ, ih, Function.iterate_succ_apply']

/-- The term `Iⁿ N` of the lower central series of a Lie ideal `I` on a Lie submodule `N`, as a
submodule of the ambient module, is obtained from `N` by `n` successive brackets with `I`. -/
theorem _root_.LieIdeal.map_incl_lcs {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] (I : LieIdeal R L)
    (N : LieSubmodule R L M) (n : ℕ) :
    (I.lcs N n).map N.incl = (fun P ↦ ⁅I, P⁆)^[n] N := by
  induction n with
  | zero =>
    rw [LieIdeal.lcs_zero, Function.iterate_zero_apply, LieModuleHom.map_top,
      LieSubmodule.range_incl]
  | succ n ih =>
    rw [LieIdeal.lcs_succ, LieSubmodule.map_bracket_eq, ih, Function.iterate_succ_apply']

section ClassTwo

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- If `⁅x, y⁆` commutes with `x` and `y`, it commutes with every element of the span of `x`, `y`
and `⁅x, y⁆`. -/
theorem lie_lie_eq_zero_of_mem_span {x y v : L} (hx : ⁅x, ⁅x, y⁆⁆ = 0)
    (hy : ⁅y, ⁅x, y⁆⁆ = 0) (hv : v ∈ Submodule.span R {x, y, ⁅x, y⁆}) : ⁅v, ⁅x, y⁆⁆ = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with hv | hv | hv <;> rw [hv] <;> simp [hx, hy]
  | zero => exact zero_lie _
  | add u v _ _ hu hv => rw [add_lie, hu, hv, add_zero]
  | smul a v _ hv => rw [smul_lie, hv, smul_zero]

/-- If `⁅x, y⁆` commutes with `x` and `y`, the bracket of two elements of the span of `x`, `y` and
`⁅x, y⁆` is a multiple of `⁅x, y⁆`. -/
theorem lie_mem_span_singleton_of_mem_span {x y u v : L} (hx : ⁅x, ⁅x, y⁆⁆ = 0)
    (hy : ⁅y, ⁅x, y⁆⁆ = 0) (hu : u ∈ Submodule.span R {x, y, ⁅x, y⁆})
    (hv : v ∈ Submodule.span R {x, y, ⁅x, y⁆}) : ⁅u, v⁆ ∈ R ∙ ⁅x, y⁆ := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    induction hv using Submodule.span_induction with
    | mem v hv =>
      have hzx : ⁅⁅x, y⁆, x⁆ = 0 := by rw [← lie_skew, hx, neg_zero]
      have hzy : ⁅⁅x, y⁆, y⁆ = 0 := by rw [← lie_skew, hy, neg_zero]
      have hyx : ⁅y, x⁆ = -⁅x, y⁆ := by rw [← lie_skew]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv] <;>
        first
        | exact Submodule.mem_span_singleton_self _
        | exact hyx ▸ neg_mem (Submodule.mem_span_singleton_self _)
        | simp [hx, hy, hzx, hzy]
    | zero => simp
    | add v w _ _ hv hw => rw [lie_add]; exact add_mem hv hw
    | smul a v _ hv => rw [lie_smul]; exact Submodule.smul_mem _ a hv
  | zero => simp
  | add u w _ _ hu hw => rw [add_lie]; exact add_mem hu hw
  | smul a u _ hu => rw [smul_lie]; exact Submodule.smul_mem _ a hu

end ClassTwo

section Quotient

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The quotient of a Lie algebra by the `k`-th term of its lower central series has vanishing
`k`-th lower central term: it is nilpotent of class at most `k`. -/
theorem lowerCentralSeries_quotient_lowerCentralSeries_eq_bot (k : ℕ) :
    lowerCentralSeries R (L ⧸ lowerCentralSeries R L L k) (L ⧸ lowerCentralSeries R L L k) k =
      ⊥ := by
  rw [← LieIdeal.lowerCentralSeries_map_eq k (LieIdeal.surjective_mkQ _), LieIdeal.map_eq_bot_iff,
    LieIdeal.mkQ_ker]

/-- The quotient of a Lie algebra by a term of its lower central series is nilpotent. -/
instance (k : ℕ) : LieRing.IsNilpotent (L ⧸ lowerCentralSeries R L L k) :=
  (isNilpotent_iff R _ _).mpr ⟨k, lowerCentralSeries_quotient_lowerCentralSeries_eq_bot R L k⟩

/-- A quotient of a nilpotent Lie algebra is nilpotent. -/
instance [LieRing.IsNilpotent L] (I : LieIdeal R L) : LieRing.IsNilpotent (L ⧸ I) :=
  (LieIdeal.surjective_mkQ I).lieAlgebra_isNilpotent

end Quotient

section NilpotencyLength

variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

omit [LieModule R L M] in
variable {R L M} in
/-- Once a term of the lower central series vanishes, so do all later terms. -/
theorem _root_.LieModule.lowerCentralSeries_eq_bot_of_le {k l : ℕ} (h : k ≤ l)
    (hk : lowerCentralSeries R L M k = ⊥) : lowerCentralSeries R L M l = ⊥ :=
  eq_bot_iff.mpr (hk ▸ LieModule.antitone_lowerCentralSeries R L M h)

/-- The lower central series of a nilpotent Lie module vanishes at its nilpotency length. -/
theorem _root_.LieModule.lowerCentralSeries_nilpotencyLength_eq_bot [LieModule.IsNilpotent L M] :
    lowerCentralSeries R L M (nilpotencyLength L M) = ⊥ := by
  rcases h : nilpotencyLength L M with _ | k
  · rw [nilpotencyLength_eq_zero_iff] at h
    exact ((LieSubmodule.subsingleton_iff R L M).mpr h).elim _ _
  · exact ((nilpotencyLength_eq_succ_iff R L M k).mp h).1

end NilpotencyLength

end TauCeti

namespace LieHom

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- A Lie homomorphism into a Lie algebra whose `k`-th lower central term vanishes kills the
`k`-th lower central term of its source. -/
theorem lowerCentralSeries_le_ker (f : L →ₗ⁅R⁆ L') {k : ℕ}
    (hk : LieModule.lowerCentralSeries R L' L' k = ⊥) :
    LieModule.lowerCentralSeries R L L k ≤ f.ker := by
  intro x hx
  have := LieIdeal.map_lowerCentralSeries_le k (f := f) (LieIdeal.mem_map hx)
  rwa [hk, LieSubmodule.mem_bot, ← LieHom.mem_ker] at this

end LieHom

/-! ### Subalgebras with nilpotent adjoint action -/

namespace LieSubalgebra

open LieModule

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (H : LieSubalgebra R L)
  (V : Type*) [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

variable {V} in
/-- If `x` is killed by `j` successive brackets with elements of `H`, then `x` maps `Hᵏ⁺ʲ V` to
`Hᵏ V`. -/
theorem lie_mem_lowerCentralSeries_of_mem_ucs {j k : ℕ} {x : L}
    (hx : x ∈ (⊥ : LieSubmodule R H L).ucs j) {v : V}
    (hv : v ∈ lowerCentralSeries R H V (k + j)) : ⁅x, v⁆ ∈ lowerCentralSeries R H V k := by
  induction j generalizing k x v with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    simp [hx0]
  | succ j ihj =>
    rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer] at hx
    induction k generalizing v with
    | zero => simp
    | succ k ihk =>
      have hle : (lowerCentralSeries R H V (k + (j + 1) + 1)).toSubmodule ≤
          (lowerCentralSeries R H V (k + 1)).toSubmodule.comap (toEnd R L V x) := by
        refine TauCeti.toSubmodule_lowerCentralSeries_succ_le fun h w hw ↦ ?_
        -- `x h w = h x w - [h, x] w`.
        have h₁ : ⁅h, ⁅x, w⁆⁆ ∈ lowerCentralSeries R H V (k + 1) := by
          rw [lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top h) (ihk hw)
        have h₂ : ⁅⁅(h : L), x⁆, w⁆ ∈ lowerCentralSeries R H V (k + 1) :=
          ihj (hx h) (by rwa [Nat.add_assoc, Nat.add_comm 1 j])
        have h₃ : ⁅x, ⁅h, w⁆⁆ = ⁅h, ⁅x, w⁆⁆ - ⁅⁅(h : L), x⁆, w⁆ := by
          rw [LieSubalgebra.coe_bracket_of_module, LieSubalgebra.coe_bracket_of_module, lie_lie]
          abel
        simpa [h₃] using sub_mem h₁ h₂
      exact hle (by rwa [Nat.add_right_comm] at hv)

section Nilpotent

variable [IsNilpotent H L]

/-- A subalgebra `H` of `L` whose adjoint action on `L` is nilpotent is a nilpotent Lie algebra. -/
instance lieRing_isNilpotent_of_lieModule_isNilpotent : LieRing.IsNilpotent H :=
  Function.Injective.lieModuleIsNilpotent (f := (LieHom.id : H →ₗ⁅R⁆ H))
    (g := H.toSubmodule.subtype) (fun x y ↦ (H.coe_bracket x y).symm) Subtype.val_injective

/-- **The intersection of the submodules `Hⁿ V`** of an `L`-module `V`, for a subalgebra `H` whose
adjoint action on `L` is nilpotent. It is stable under `L`, although the submodules `Hⁿ V` are
stable only under `H`. -/
def iInfLowerCentralSeries : LieSubmodule R L V where
  toSubmodule := (⨅ n, lowerCentralSeries R H V n).toSubmodule
  lie_mem {x v} hv := by
    obtain ⟨j, hj⟩ := (isNilpotent_iff_exists_ucs_eq_top (R := R) (L := H) (M := L)).1 inferInstance
    refine (LieSubmodule.mem_iInf _).2 fun n ↦
      H.lie_mem_lowerCentralSeries_of_mem_ucs (j := j) (hj ▸ LieSubmodule.mem_top x) ?_
    exact (LieSubmodule.mem_iInf _).1 hv _

@[simp]
theorem mem_iInfLowerCentralSeries {v : V} :
    v ∈ H.iInfLowerCentralSeries V ↔ ∀ n, v ∈ lowerCentralSeries R H V n :=
  LieSubmodule.mem_iInf _

@[simp]
theorem restr_iInfLowerCentralSeries :
    (H.iInfLowerCentralSeries V).restr H = ⨅ n, lowerCentralSeries R H V n :=
  (rfl)

theorem iInfLowerCentralSeries_eq_bot_iff :
    H.iInfLowerCentralSeries V = ⊥ ↔ ⨅ n, lowerCentralSeries R H V n = ⊥ := by
  simp [LieSubmodule.eq_bot_iff]

/-- Let `H` be a subalgebra of `L` whose adjoint action on `L` is nilpotent. If an irreducible
`L`-module `V` has nonzero coinvariants `V ⧸ H V`, then the intersection of the submodules `Hⁿ V` is
zero. -/
theorem iInf_lowerCentralSeries_eq_bot_of_isIrreducible [IsIrreducible R L V]
    (h : lowerCentralSeries R H V 1 ≠ ⊤) : ⨅ n, lowerCentralSeries R H V n = ⊥ := by
  by_contra hne
  have hW : H.iInfLowerCentralSeries V = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left
      ((H.iInfLowerCentralSeries_eq_bot_iff V).not.2 hne)
  exact h (eq_top_iff.2 fun v _ ↦
    (H.mem_iInfLowerCentralSeries V).1 (hW ▸ LieSubmodule.mem_top v) 1)

end Nilpotent

end LieSubalgebra
