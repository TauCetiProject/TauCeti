/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Weights.Killing

/-!
# Simultaneous eigenvectors of a subalgebra

Let `H` be a subalgebra of a Lie algebra `L` acting on a module `M`. A vector `v` on which every
element of `H` acts by a scalar is a **simultaneous eigenvector**, its eigenvalue being the
function `chi : H → R` that records those scalars. This file collects facts about such a vector.
When `H` is nilpotent, it lies in the generalized weight space of its eigenvalue. And applying to
it an eigenvector `f` of the adjoint action shifts its eigenvalue by that of `f`, once per
application; this second fact is stated both for the whole subalgebra `H`, as a statement about
weight spaces, and for one element of `L` at a time, where it needs no subalgebra at all.

Both are stated over a commutative ring; only the generalized-weight-space result,
`TauCeti.mem_genWeightSpace_of_forall_lie_eq_smul`, assumes the subalgebra is nilpotent. The
Cartan subalgebra of a Lie algebra with non-degenerate Killing form, where the eigenvalue of `f`
is a root, is the case the weight theory uses, and
`TauCeti.lie_pow_toEnd_eq_smul_of_mem_rootSpace` records it.

For an arbitrary family of elements of `L`, the bracket adds simultaneous eigenvalues: those of
the adjoint action on `L` to those of the action on a Lie module. Consequently, the bracket carries
the sums of the simultaneous eigenspaces with eigenvalues in any additive subsemigroup, such as the
set of all integral eigenvalues, in `L` and in a module into the latter sum; for the adjoint
module, such a sum is closed under the bracket. An automorphism whose inverse acts on the family
by a coreflection `Hₖ ↦ Hₖ - CMₖᵢ • Hᵢ` carries each simultaneous eigenspace into the one of the
correspondingly reflected eigenvalues.

These shifts make every element of positive degree act nilpotently: on a Noetherian module that is
torsion-free as an abelian group, such as a finite-dimensional vector space in characteristic zero,
the action of a sum of `ad h`-eigenvectors of positive integer eigenvalues raises the eigenvalue of
the commutator with the action of `h` on the endomorphisms of the module, and only finitely many
integer eigenvalues occur there. No assumption on the eigenvalues of `h` on the module is needed.
This is how the elements of the positive nilradical of a Borel subalgebra are seen to act
nilpotently, through the principal grading.

Dually, a linear functional, or more generally a linear map to a torsion-free module, that
precomposition with the action of an element scales by `c` detects weights: over an integral
domain it can be nonzero on a generalized weight vector only if `c` is the value of the weight. For
a linear functional, this says that it is an eigenvector of eigenvalue `-c` for the contragredient
action. This is how a weight is read off a coordinate of a vector in an explicit model.

## Main results

* `TauCeti.lie_mem_iInf_eigenspace_toEnd_add`: for any family of elements, the bracket adds the
  simultaneous adjoint eigenvalues to the simultaneous eigenvalues on a Lie module.
* `TauCeti.lie_mem_biSup_iInf_eigenspace_toEnd`: the bracket respects the sums of simultaneous
  eigenspaces with eigenvalues in an additive subsemigroup; for the adjoint module, such a sum is
  closed under the bracket.
* `TauCeti.lie_mem_biSup_iInf_eigenspace_toEnd_intCast`: the same for integral eigenvalues in an
  additive subsemigroup.
* `TauCeti.lie_mem_iSup_iInf_eigenspace_toEnd`: the same for all integral eigenvalues.
* `LieEquiv.apply_mem_iInf_eigenspace_of_symm_apply`: an automorphism whose inverse acts on the
  family by a coreflection carries simultaneous eigenspaces to those of the reflected eigenvalues.
* `TauCeti.mem_genWeightSpace_of_forall_lie_eq_smul`: a simultaneous eigenvector of `H` lies in the
  generalized weight space of its eigenvalue, at nilpotency index one.
* `TauCeti.lie_mem_weightSpace_of_mem_weightSpace`: if `H` acts on `f` by `psi` under the adjoint
  action, then `f` carries the weight space of `chi` into that of `psi + chi`.
* `TauCeti.lie_mem_eigenspace_toEnd_add`: for a single `h : L`, an `ad h`-eigenvector of
  eigenvalue `a` maps an `h`-eigenvector of eigenvalue `b` in a module to one of eigenvalue
  `a + b`.
* `TauCeti.lie_pow_toEnd_eq_smul`: for a single `x : L`, applying an `x`-eigenvector `f` of
  eigenvalue `c` to an `x`-eigenvector of eigenvalue `a`, `k` times, gives an `x`-eigenvector of
  eigenvalue `a + k c`.
* `TauCeti.isNilpotent_toEnd_of_mem_iSup_eigenspace_ad`: a sum of `ad h`-eigenvectors with positive
  integer eigenvalues acts nilpotently on a Noetherian module that is torsion-free as an abelian
  group.
* `TauCeti.apply_eq_of_mem_genWeightSpace`: dually, a linear map `φ` to a torsion-free module, such
  as a linear functional, with `φ ⁅x, m⁆ = c • φ m` for all `m`, which does not vanish on a
  generalized weight vector of weight `chi`, forces `chi x = c`.
* `TauCeti.lie_pow_toEnd_eq_smul_of_mem_rootSpace`: the specialization of the shift to a vector of
  the root space of `psi`, which is an adjoint eigenvector of weight `psi` by
  `LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace`.
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module

universe u v w

section AdjointFamily

variable {B R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {H : B → L}
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- **The bracket adds eigenvalues.** If `x` is an eigenvector of `ad h` of eigenvalue `a` and `v`
is an eigenvector of `h` acting on a Lie module of eigenvalue `b`, then `⁅x, v⁆` is an eigenvector
of `h` of eigenvalue `a + b`. -/
theorem lie_mem_eigenspace_toEnd_add {h x : L} {v : M} {a b : R}
    (hx : x ∈ (ad R L h).eigenspace a) (hv : v ∈ (toEnd R L M h).eigenspace b) :
    ⁅x, v⁆ ∈ (toEnd R L M h).eigenspace (a + b) := by
  rw [Module.End.mem_eigenspace_iff, ad_apply] at hx
  rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply] at hv ⊢
  rw [leibniz_lie h x v, hx, hv, smul_lie, lie_smul, add_smul]

/-- The bracket of a simultaneous eigenvector of the `ad Hᵢ` of eigenvalues `χ` with a
simultaneous eigenvector of the `Hᵢ` acting on a Lie module, of eigenvalues `ψ`, is a simultaneous
eigenvector of eigenvalues `χ + ψ`, by the Leibniz rule. -/
theorem lie_mem_iInf_eigenspace_toEnd_add {χ ψ : B → R} {x : L} {m : M}
    (hx : x ∈ ⨅ i, (ad R L (H i)).eigenspace (χ i))
    (hm : m ∈ ⨅ i, (toEnd R L M (H i)).eigenspace (ψ i)) :
    ⁅x, m⁆ ∈ ⨅ i, (toEnd R L M (H i)).eigenspace (χ i + ψ i) := by
  simp only [Submodule.mem_iInf] at hx hm ⊢
  exact fun i ↦ lie_mem_eigenspace_toEnd_add (hx i) (hm i)

/-- For an additive subsemigroup `S` of eigenvalue families, the bracket carries the sum of the
simultaneous eigenspaces of the `ad Hᵢ` with eigenvalues in `S`, applied to the sum of the
simultaneous eigenspaces of the `Hᵢ` acting on a Lie module with eigenvalues in `S`, into the
latter, since the bracket adds eigenvalues. For the adjoint module, this says that the sum of the
simultaneous eigenspaces of the `ad Hᵢ` with eigenvalues in `S` is closed under the bracket. -/
theorem lie_mem_biSup_iInf_eigenspace_toEnd {S : AddSubsemigroup (B → R)} {x : L} {m : M}
    (hx : x ∈ ⨆ χ ∈ S, ⨅ i, (ad R L (H i)).eigenspace (χ i))
    (hm : m ∈ ⨆ χ ∈ S, ⨅ i, (toEnd R L M (H i)).eigenspace (χ i)) :
    ⁅x, m⁆ ∈ ⨆ χ ∈ S, ⨅ i, (toEnd R L M (H i)).eigenspace (χ i) := by
  rw [iSup_subtype'] at hx hm ⊢
  induction hx using Submodule.iSup_induction' with
  | mem χ x hx =>
    induction hm using Submodule.iSup_induction' with
    | mem ψ m hm =>
      refine Submodule.mem_iSup_of_mem ⟨χ + ψ, add_mem χ.property ψ.property⟩ ?_
      simpa only [Pi.add_apply] using lie_mem_iInf_eigenspace_toEnd_add hx hm
    | zero => simp
    | add m₁ m₂ _ _ h₁ h₂ => rw [lie_add]; exact add_mem h₁ h₂
  | zero => simp
  | add x₁ x₂ _ _ h₁ h₂ => rw [add_lie]; exact add_mem h₁ h₂

/-- For an additive subsemigroup `S` of integral eigenvalue families, the bracket carries the sum of
the simultaneous eigenspaces of the `ad Hᵢ` with eigenvalues in `S`, applied to the sum of the
simultaneous eigenspaces of the `Hᵢ` acting on a Lie module with eigenvalues in `S`, into the
latter. This is `TauCeti.lie_mem_biSup_iInf_eigenspace_toEnd` for the image of `S` under the
integer cast. -/
theorem lie_mem_biSup_iInf_eigenspace_toEnd_intCast {S : AddSubsemigroup (B → ℤ)} {x : L} {m : M}
    (hx : x ∈ ⨆ χ ∈ S, ⨅ i, (ad R L (H i)).eigenspace (χ i : R))
    (hm : m ∈ ⨆ χ ∈ S, ⨅ i, (toEnd R L M (H i)).eigenspace (χ i : R)) :
    ⁅x, m⁆ ∈ ⨆ χ ∈ S, ⨅ i, (toEnd R L M (H i)).eigenspace (χ i : R) := by
  set S' := S.map (AddMonoidHom.compLeft (Int.castAddHom R) B).toAddHom
  have hL : ⨆ χ ∈ S, ⨅ i, (ad R L (H i)).eigenspace (χ i : R) =
      ⨆ χ ∈ S', ⨅ i, (ad R L (H i)).eigenspace (χ i) := by
    simp [S', iSup_and, iSup_comm (ι := B → R)]
  have hM : ⨆ χ ∈ S, ⨅ i, (toEnd R L M (H i)).eigenspace (χ i : R) =
      ⨆ χ ∈ S', ⨅ i, (toEnd R L M (H i)).eigenspace (χ i) := by
    simp [S', iSup_and, iSup_comm (ι := B → R)]
  rw [hL] at hx
  rw [hM] at hm ⊢
  exact lie_mem_biSup_iInf_eigenspace_toEnd hx hm

/-- The bracket carries the sum of the simultaneous eigenspaces of the `ad Hᵢ` with integral
eigenvalues, applied to the sum of the simultaneous eigenspaces of the `Hᵢ` acting on a Lie module
with integral eigenvalues, into the latter, since the bracket adds eigenvalues. For the adjoint
module, this says that the sum of the simultaneous eigenspaces of the `ad Hᵢ` with integral
eigenvalues is closed under the bracket. -/
theorem lie_mem_iSup_iInf_eigenspace_toEnd {x : L} {m : M}
    (hx : x ∈ ⨆ χ : B → ℤ, ⨅ i, (ad R L (H i)).eigenspace (χ i : R))
    (hm : m ∈ ⨆ χ : B → ℤ, ⨅ i, (toEnd R L M (H i)).eigenspace (χ i : R)) :
    ⁅x, m⁆ ∈ ⨆ χ : B → ℤ, ⨅ i, (toEnd R L M (H i)).eigenspace (χ i : R) := by
  simpa using lie_mem_biSup_iInf_eigenspace_toEnd_intCast (S := ⊤) (by simpa using hx)
    (by simpa using hm)

/-- An automorphism whose inverse acts on the `Hₖ` by the coreflection `Hₖ ↦ Hₖ - CMₖᵢ • Hᵢ`
carries the simultaneous eigenspace of the eigenvalues `χ` into that of the reflected eigenvalues
`χ - χᵢ • CM.col i`. -/
theorem _root_.LieEquiv.apply_mem_iInf_eigenspace_of_symm_apply (τ : L ≃ₗ⁅R⁆ L)
    {CM : Matrix B B R} {i : B} (hτ : ∀ k, τ.symm (H k) = H k - CM k i • H i) {χ : B → R}
    {x : L} (hx : x ∈ ⨅ k, (ad R L (H k)).eigenspace (χ k)) :
    τ x ∈ ⨅ k, (ad R L (H k)).eigenspace ((χ - χ i • CM.col i) k) := by
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff, ad_apply] at hx ⊢
  intro k
  calc ⁅H k, τ x⁆ = τ ⁅τ.symm (H k), x⁆ := by rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
    _ = ((χ - χ i • CM.col i) k) • τ x := by
      rw [hτ, sub_lie, smul_lie, hx k, hx i, smul_smul, ← sub_smul, map_smul]
      simp [Matrix.col_apply, mul_comm]

end AdjointFamily

section CommRing

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
  {H : LieSubalgebra R L} {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M]
  [LieModule R L M]

variable [LieRing.IsNilpotent ↥H] in
/-- An eigenvector for the whole subalgebra `H` lies in the generalized weight space of its
eigenvalue: an honest simultaneous eigenvector is a generalized one, at nilpotency index one. -/
theorem mem_genWeightSpace_of_forall_lie_eq_smul {chi : H → R} {v : M}
    (hv : ∀ x : H, ⁅(x : L), v⁆ = chi x • v) : v ∈ genWeightSpace M chi :=
  weightSpace_le_genWeightSpace (M := M) chi <| (mem_weightSpace chi v).mpr fun x => by
    rw [LieSubalgebra.coe_bracket_of_module]
    exact hv x

/-- **Applying an adjoint eigenvector shifts the weight.** If `H` acts on `f` through `psi` under
the adjoint action and `v` lies in the weight space of `chi`, then `⁅f, v⁆` lies in the weight space
of `psi + chi`. -/
theorem lie_mem_weightSpace_of_mem_weightSpace {f : L} {psi : H → R}
    (hf : ∀ x : H, ⁅(x : L), f⁆ = psi x • f) {chi : H → R} {v : M}
    (hv : v ∈ weightSpace M chi) : ⁅f, v⁆ ∈ weightSpace M (psi + chi) := by
  rw [mem_weightSpace] at hv ⊢
  intro x
  have hvx := hv x
  simp only [LieSubalgebra.coe_bracket_of_module] at hvx ⊢
  rw [leibniz_lie, hf, hvx, smul_lie, lie_smul, Pi.add_apply, add_smul]

/-- **Applying an adjoint eigenvector shifts the eigenvalue.** If `x` acts on `v` by `a` and `f`
is an eigenvector of `ad x` of eigenvalue `c`, then `x` acts on `fᵏ v` by `a + k c`.

Each application of `f` costs one `c` by the Leibniz rule, and the statement is the induction on
`k` that accumulates the cost. The vector `fᵏ v` is allowed to be zero, when the statement is
vacuous. -/
theorem lie_pow_toEnd_eq_smul {x f : L} {a c : R} {v : M} (hv : ⁅x, v⁆ = a • v)
    (hf : ⁅x, f⁆ = c • f) (k : ℕ) :
    ⁅x, ((toEnd R L M f) ^ k) v⁆ = (a + k * c) • ((toEnd R L M f) ^ k) v := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
      have hstep : ∀ m : M, ((toEnd R L M f) ^ (k + 1)) m = ⁅f, ((toEnd R L M f) ^ k) m⁆ := by
        intro m
        rw [pow_succ', mul_apply_eq_comp, toEnd_apply_apply]
      rw [hstep, leibniz_lie, hf, ih, smul_lie, lie_smul, ← add_smul]
      congr 1
      push_cast
      ring

end CommRing

section Domain

variable {R : Type u} {L : Type v} [CommRing R] [IsDomain R] [LieRing L] [LieAlgebra R L]
  [LieRing.IsNilpotent L] {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M]
  [LieModule R L M]

/-- **A linear map on which an element acts by a scalar reads off a generalized weight.** If
`φ ⁅x, m⁆ = c • φ m` for every `m`, with `φ` taking values in a torsion-free module, and `v` lies
in the generalized weight space of `chi`, then `φ v` is killed by a power of `c - chi x`; so
`chi x = c` as soon as `φ v ≠ 0`. The main case is a linear functional: the hypothesis says that
precomposition with the action of `x` scales `φ` by `c`, so that `φ` is an eigenvector of eigenvalue
`-c` for the contragredient action `⁅x, φ⁆ = -(φ ∘ ⁅x, ·⁆)`. -/
theorem apply_eq_of_mem_genWeightSpace {N : Type*} [AddCommGroup N] [Module R N]
    [Module.IsTorsionFree R N] {chi : L → R} {v : M} (hv : v ∈ genWeightSpace M chi)
    (x : L) (φ : M →ₗ[R] N) {c : R} (hφ : ∀ m, φ ⁅x, m⁆ = c • φ m) (hv0 : φ v ≠ 0) :
    chi x = c := by
  obtain ⟨k, hk⟩ := (mem_genWeightSpace M chi v).mp hv x
  have key : ∀ n : ℕ, φ (((toEnd R L M x - chi x • 1) ^ n) v) = (c - chi x) ^ n • φ v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, map_sub, toEnd_apply_apply, hφ,
        LinearMap.smul_apply, one_apply_eq_self, map_smul, ih, smul_smul, smul_smul, ← sub_smul,
        ← sub_mul, pow_succ']
  have h0 := key k
  rw [hk, map_zero, eq_comm, smul_eq_zero] at h0
  exact (sub_eq_zero.mp (pow_eq_zero_iff'.mp (h0.resolve_right hv0)).1).symm

end Domain

section PositiveDegree

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L] {M : Type w}
  [AddCommGroup M] [Module R M] [HasUniqueDiv M] [IsNoetherian R M] [LieRingModule L M]
  [LieModule R L M]

/-- Only finitely many eigenspaces at the integers of an endomorphism of a Noetherian module that
is torsion-free as an abelian group are nonzero: they are its eigenspaces as an endomorphism of
the abelian group, hence independent. -/
private theorem finite_ne_bot_eigenspace_intCast (f : Module.End R M) :
    {j : ℤ | f.eigenspace (j : R) ≠ ⊥}.Finite := by
  have hE (j : ℤ) : (f.eigenspace (j : R)).restrictScalars ℤ =
      Module.End.eigenspace (f.restrictScalars ℤ) j := by
    ext v
    simp [Int.cast_smul_eq_zsmul]
  refine Submodule.finite_ne_bot_of_iSupIndep fun j ↦ ?_
  simpa [← Submodule.disjoint_restrictScalars_iff ℤ, hE] using
    Module.End.eigenspaces_iSupIndep (f.restrictScalars ℤ) j

/-- **Elements of positive degree act nilpotently.** Let `h : L` act on a Noetherian module `M`
that is torsion-free as an abelian group, for instance a finite-dimensional vector space in
characteristic zero. Then every sum `x` of eigenvectors of `ad h` with positive integer eigenvalues
acts nilpotently on `M`.

The proof grades `Module.End R M` by the integer eigenspaces of the commutator with the action of
`h`. The action of `x` lies in the positive degrees, the commutator is a derivation of the
composition, and only finitely many degrees occur, so a high enough power of `x` vanishes. In
particular `h` itself need not act with integer eigenvalues. -/
theorem isNilpotent_toEnd_of_mem_iSup_eigenspace_ad {h x : L}
    (hx : x ∈ ⨆ (j : ℤ) (_ : 0 < j), (ad R L h).eigenspace (j : R)) :
    IsNilpotent (toEnd R L M x) := by
  have : HasUniqueDiv (Module.End R M) := ⟨fun n hn A B hAB ↦ LinearMap.ext fun m ↦
    nsmul_right_injective hn (by simpa using LinearMap.congr_fun hAB m)⟩
  set E : ℤ → Submodule R (Module.End R M) :=
    fun j ↦ (toEnd R L (Module.End R M) h).eigenspace (j : R)
  set F : ℤ → Submodule R (Module.End R M) := fun n ↦ ⨆ (q : ℤ) (_ : n ≤ q), E q
  -- the commutator with the action of `h` is a derivation, so the degrees of a product add
  have hmul (a b : ℤ) : E a * E b ≤ E (a + b) := Submodule.mul_le.mpr fun A hA B hB ↦ by
    simp only [E, Module.End.mem_eigenspace_iff, toEnd_apply_apply] at hA hB ⊢
    ext m
    have hA' := LinearMap.congr_fun hA (B m)
    have hB' := LinearMap.congr_fun hB m
    simp only [LieHom.lie_apply, LinearMap.smul_apply] at hA' hB' ⊢
    have hB'' : B ⁅h, m⁆ = ⁅h, B m⁆ - (b : R) • B m := by rw [← hB']; abel
    have hA'' : A ⁅h, B m⁆ = ⁅h, A (B m)⁆ - (a : R) • A (B m) := by rw [← hA']; abel
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hB'', map_sub, map_smul, hA'', Int.cast_add,
      add_smul]
    abel
  -- the action of `x` has positive degree, since the action is a morphism of Lie algebras
  have hxE : toEnd R L M x ∈ ⨆ (k : ℤ) (_ : 0 < k), E k := by
    refine (iSup₂_le fun k hk y hy ↦ ?_ : _ ≤ (⨆ (k : ℤ) (_ : 0 < k), E k).comap
      (toEnd R L M : L →ₗ[R] Module.End R M)) hx
    refine le_iSup₂_of_le (f := fun (k : ℤ) (_ : 0 < k) ↦ E k) k hk le_rfl ?_
    rw [Module.End.mem_eigenspace_iff, ad_apply] at hy
    simp only [E, Module.End.mem_eigenspace_iff, toEnd_apply_apply]
    ext m
    simp [LieHom.lie_apply, ← lie_lie, hy, smul_lie]
  have hstep (n : ℤ) : (⨆ (k : ℤ) (_ : 0 < k), E k) * F n ≤ F (n + 1) := by
    simp only [F, Submodule.iSup_mul, Submodule.mul_iSup]
    exact iSup₂_le fun q hq ↦ iSup₂_le fun k hk ↦ (hmul k q).trans <|
      le_iSup₂_of_le (f := fun (q : ℤ) (_ : n + 1 ≤ q) ↦ E q) (k + q) (by omega) le_rfl
  have hpow (n : ℕ) : toEnd R L M x ^ (n + 1) ∈ F (n + 1) := by
    induction n with
    | zero =>
      simpa using (iSup₂_le fun k hk ↦ le_iSup₂_of_le (f := fun (q : ℤ) (_ : 1 ≤ q) ↦ E q) k
        (by omega) le_rfl : ⨆ (k : ℤ) (_ : 0 < k), E k ≤ F 1) hxE
    | succ n ih =>
      rw [pow_succ', Nat.cast_succ]
      exact hstep _ (Submodule.mul_mem_mul hxE ih)
  -- above the finitely many degrees that occur, `F` vanishes
  obtain ⟨hi, hhi⟩ := (finite_ne_bot_eigenspace_intCast (toEnd R L (Module.End R M) h)).bddAbove
  have hF : F (hi.toNat + 1) = ⊥ := eq_bot_iff.mpr <| iSup₂_le fun q hq ↦ by
    by_contra hne
    have := hhi (show E q ≠ ⊥ from fun h ↦ hne h.le)
    omega
  have := hpow hi.toNat
  rw [hF, Submodule.mem_bot] at this
  exact ⟨_, this⟩

end PositiveDegree

section Killing

variable {K : Type u} {L : Type v} [Field K] [PerfectField K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M]
  [LieModule K L M]

/-- **Lowering by a root vector shifts the weight.** If `H` acts on `v` through the linear form
`chi` and `f` lies in the root space of `psi`, then `H` acts on `fᵏ v` through `chi + k psi`. -/
theorem lie_pow_toEnd_eq_smul_of_mem_rootSpace {chi psi : H → K} {v : M}
    (hv : ∀ x : H, ⁅(x : L), v⁆ = chi x • v) {f : L} (hf : f ∈ rootSpace H psi) (k : ℕ) (x : H) :
    ⁅(x : L), ((toEnd K L M f) ^ k) v⁆ = (chi x + k * psi x) • ((toEnd K L M f) ^ k) v := by
  refine lie_pow_toEnd_eq_smul (hv x) ?_ k
  rw [← LieSubalgebra.coe_bracket_of_module]
  exact IsKilling.lie_eq_smul_of_mem_rootSpace hf x

end Killing

end TauCeti
