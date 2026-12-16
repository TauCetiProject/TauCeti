/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Basic
public import TauCeti.Geometry.ScatteringDiagram.SkewLattice.Transvection

/-!
# Lattice seeds and their signed mutation

A *lattice seed* in a `TauCeti.SkewLatticeDatum` `(N, N_uf, N°, {-, -})` is an indexed family
`e : K → N_uf` of mutable vectors together with positive integer weights `d_k` such that
`d_k e_k ∈ N°`. The family may be linearly dependent, may contain repetitions and need not
span `N_uf`. Its exchange matrix `ε_ij = {e_i, e_j} d_j` has integer entries, and the weights
`(d_i)` are a skew-symmetrizer of it.

For a direction `k` and a sign `σ = ±1`, the *signed mutation* `μ_k^σ` replaces `e_k` by `-e_k`
and `e_i` by `e_i + [σ ε_ik]₊ e_k` for `i ≠ k`, keeping the weights. We prove that

* mutation preserves the lattice conditions (it is a lattice seed again);
* the exchange matrix of `μ_k^σ s` is the matrix mutation of the exchange matrix of `s`, for
  either sign (`TauCeti.SkewLatticeDatum.LatticeSeed.exchangeMatrix_mutation`);
* `μ_k^{-σ}` is inverse to `μ_k^σ` (`TauCeti.SkewLatticeDatum.LatticeSeed.mutation_mutation_neg`);
* mutating twice with the same sign is the image of the seed under the automorphism
  `n ↦ n + σ {n, e_k} d_k e_k` of the fixed lattice datum, a transvection
  (`TauCeti.SkewLatticeDatum.LatticeSeed.mutation_mutation_eq_map_transvection`).

Seed isomorphisms (`TauCeti.SkewLatticeDatum.LatticeSeed.Iso`) are isomorphisms of skew lattice
data together with a relabelling of the index type carrying the mutable family and its weights
to their counterparts; they preserve exchange matrices and commute with mutation.

The lattice seeds of Gross, Hacking, Keel and Kontsevich are finite families. Nothing here
uses finiteness of the index type, so it is not assumed.

## References

* M. Gross, P. Hacking and S. Keel, *Birational geometry of cluster algebras*, Algebraic
  Geometry 2 (2015), §2, (2.3)–(2.4).
* M. Gross, P. Hacking, S. Keel and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. 31 (2018), §1.3 and Appendix A.
* V. V. Fock and A. B. Goncharov, *Cluster ensembles, quantization and the dilogarithm*,
  Ann. Sci. Éc. Norm. Supér. 42 (2009), §1.2.
-/

public section

noncomputable section

namespace TauCeti.SkewLatticeDatum

variable {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]

/-- A *lattice seed* of a skew lattice datum `d`, indexed by `K`: a family `e : K → N_uf` of
mutable vectors with positive integer weights `d_k` such that `d_k e_k ∈ N°`. The family may be
dependent, may repeat vectors and need not span `N_uf`. -/
structure LatticeSeed (d : SkewLatticeDatum N) (K : Type*) where
  /-- The mutable vectors `e_k ∈ N_uf`. -/
  vec : K → d.unfrozen
  /-- The weights `d_k`. -/
  weight : K → ℕ
  /-- The weights are positive. -/
  weight_pos : ∀ k, 0 < weight k
  /-- Each weighted vector `d_k e_k` lies in `N°`. -/
  weight_smul_mem : ∀ k, weight k • (vec k : N) ∈ d.dualSublattice

namespace LatticeSeed

variable {d : SkewLatticeDatum N} {K : Type*}

/-- Two lattice seeds are equal if they have the same vectors and weights. -/
@[ext]
theorem ext {s t : d.LatticeSeed K} (hv : s.vec = t.vec) (hw : s.weight = t.weight) : s = t := by
  cases s
  cases t
  cases hv
  cases hw
  rfl

variable (s : d.LatticeSeed K)

/-- Each weighted vector `d_k e_k` lies in `N°`, with the weight acting as an integer. -/
theorem intCast_weight_smul_mem (k : K) : (s.weight k : ℤ) • (s.vec k : N) ∈ d.dualSublattice := by
  simpa only [natCast_zsmul] using s.weight_smul_mem k

/-- The weighted vector `d_k e_k` as an element of `N_uf ∩ N°`. -/
def weightedVec (k : K) : ↥(d.unfrozen ⊓ d.dualSublattice) :=
  ⟨s.weight k • (s.vec k : N), nsmul_mem (s.vec k).property _, s.weight_smul_mem k⟩

/-- The underlying vector of `weightedVec`. -/
@[simp]
theorem coe_weightedVec (k : K) : (s.weightedVec k : N) = s.weight k • (s.vec k : N) :=
  (rfl)

/-- The *exchange matrix* `ε_ij = {e_i, e_j} d_j` of a lattice seed. Its entries are integers
since `e_i ∈ N_uf` and `d_j e_j ∈ N°`. -/
def exchangeMatrix : Matrix K K ℤ :=
  Matrix.of fun i j ↦ d.integralFlip (s.weightedVec j) (s.vec i)

/-- The entries of the exchange matrix are `ε_ij = {e_i, e_j} d_j`. -/
@[simp]
theorem intCast_exchangeMatrix_apply (i j : K) :
    (s.exchangeMatrix i j : ℚ) = d.form (s.vec i) (s.vec j) * s.weight j := by
  simp [exchangeMatrix, mul_comm]

/-- The exchange matrix has zero diagonal. -/
@[simp]
theorem exchangeMatrix_apply_self (k : K) : s.exchangeMatrix k k = 0 :=
  Int.cast_injective (α := ℚ) (by simp)

/-- The weights `(d_i)` skew-symmetrize the exchange matrix: `d_i ε_ij = -d_j ε_ji`. -/
theorem isSkewSymmetrizer_exchangeMatrix :
    s.exchangeMatrix.IsSkewSymmetrizer fun k ↦ (s.weight k : ℤ) where
  pos k := Int.natCast_pos.mpr (s.weight_pos k)
  mul_apply i j := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [intCast_exchangeMatrix_apply, intCast_exchangeMatrix_apply, d.form_skew (s.vec i : N)]
    ring

/-- `d_i [σ ε_ik]₊ = d_k [-σ ε_ki]₊`, which makes the mutated weighted vectors lie in `N°`. -/
private theorem weight_mul_posPart (σ : ℤˣ) (i k : K) :
    (s.weight i : ℤ) * ((σ : ℤ) * s.exchangeMatrix i k)⁺ =
      s.weight k * (-((σ : ℤ) * s.exchangeMatrix k i))⁺ := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa [posPart_neg] using s.isSkewSymmetrizer_exchangeMatrix.mul_posPart i k
  · simpa [posPart_neg] using s.isSkewSymmetrizer_exchangeMatrix.mul_negPart i k

section Mutation

variable [DecidableEq K]

/-- The mutated vectors `e_k ↦ -e_k` and `e_i ↦ e_i + [σ ε_ik]₊ e_k` for `i ≠ k`. -/
private def mutationVec (k : K) (σ : ℤˣ) (i : K) : d.unfrozen :=
  if i = k then -s.vec k else s.vec i + ((σ : ℤ) * s.exchangeMatrix i k)⁺ • s.vec k

private theorem weight_smul_mutationVec_mem (k : K) (σ : ℤˣ) (i : K) :
    s.weight i • (s.mutationVec k σ i : N) ∈ d.dualSublattice := by
  unfold mutationVec
  split_ifs with h
  · subst h
    simpa using neg_mem (s.weight_smul_mem i)
  · have h' : (s.weight i : ℤ) • (((σ : ℤ) * s.exchangeMatrix i k)⁺ • (s.vec k : N)) =
        (-((σ : ℤ) * s.exchangeMatrix k i))⁺ • ((s.weight k : ℤ) • (s.vec k : N)) := by
      rw [smul_smul, smul_smul, s.weight_mul_posPart σ i k, mul_comm]
    rw [Submodule.coe_add, smul_add, Submodule.coe_smul]
    refine add_mem (s.weight_smul_mem i) ?_
    rw [← natCast_zsmul, h']
    exact d.dualSublattice.smul_mem _ (s.intCast_weight_smul_mem k)

/-- The *signed mutation* `μ_k^σ` of a lattice seed in direction `k` with sign `σ = ±1`:
`e_k ↦ -e_k` and `e_i ↦ e_i + [σ ε_ik]₊ e_k` for `i ≠ k`, keeping the weights. -/
def mutation (k : K) (σ : ℤˣ) : d.LatticeSeed K where
  vec := s.mutationVec k σ
  weight := s.weight
  weight_pos := s.weight_pos
  weight_smul_mem := s.weight_smul_mutationVec_mem k σ

variable (k : K) (σ : ℤˣ)

/-- Mutation in direction `k` negates `e_k`. -/
@[simp]
theorem mutation_vec_self : (s.mutation k σ).vec k = -s.vec k := by
  simp [mutation, mutationVec]

/-- Mutation in direction `k` sends `e_i` to `e_i + [σ ε_ik]₊ e_k` for `i ≠ k`. -/
theorem mutation_vec_of_ne {i : K} (hi : i ≠ k) :
    (s.mutation k σ).vec i = s.vec i + ((σ : ℤ) * s.exchangeMatrix i k)⁺ • s.vec k := by
  simp [mutation, mutationVec, hi]

/-- Mutation keeps the weights. -/
@[simp]
theorem mutation_weight : (s.mutation k σ).weight = s.weight :=
  (rfl)

/-- Mutation in direction `k` negates the column `k` of the exchange matrix. -/
@[simp]
theorem exchangeMatrix_mutation_apply_right_self (i : K) :
    (s.mutation k σ).exchangeMatrix i k = -s.exchangeMatrix i k := by
  apply Int.cast_injective (α := ℚ)
  obtain rfl | hi := eq_or_ne i k
  · simp
  simp [mutation_vec_of_ne _ _ _ hi]

/-- Mutation in direction `k` negates the row `k` of the exchange matrix. -/
@[simp]
theorem exchangeMatrix_mutation_apply_left_self (j : K) :
    (s.mutation k σ).exchangeMatrix k j = -s.exchangeMatrix k j := by
  apply Int.cast_injective (α := ℚ)
  obtain rfl | hj := eq_or_ne j k
  · simp
  simp [mutation_vec_of_ne _ _ _ hj]

/-- The exchange matrix of a mutated lattice seed is the matrix mutation of its exchange matrix,
whatever the sign of the mutation. -/
theorem exchangeMatrix_mutation :
    (s.mutation k σ).exchangeMatrix =
      matrixMutation (Function.Embedding.refl K) s.exchangeMatrix k := by
  ext i j
  obtain rfl | hi := eq_or_ne i k
  · simp
  obtain rfl | hj := eq_or_ne j k
  · simp
  have key : (s.mutation k σ).exchangeMatrix i j = s.exchangeMatrix i j +
      ((σ : ℤ) * s.exchangeMatrix i k)⁺ * s.exchangeMatrix k j +
        s.exchangeMatrix i k * (-((σ : ℤ) * s.exchangeMatrix k j))⁺ := by
    have hw := s.weight_mul_posPart σ j k
    apply Int.cast_injective (α := ℚ)
    simp only [intCast_exchangeMatrix_apply, mutation_vec_of_ne _ _ _ hi,
      mutation_vec_of_ne _ _ _ hj, mutation_weight, Submodule.coe_add, Submodule.coe_smul, map_add,
      map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul, form_self, mul_zero,
      add_zero, Int.cast_add, Int.cast_mul]
    generalize ((σ : ℤ) * s.exchangeMatrix i k)⁺ = p at *
    generalize ((σ : ℤ) * s.exchangeMatrix j k)⁺ = q at *
    generalize (-((σ : ℤ) * s.exchangeMatrix k j))⁺ = r at *
    have hw' : (s.weight j : ℚ) * q = s.weight k * r := by exact_mod_cast hw
    linear_combination d.form (s.vec i) (s.vec k) * hw'
  rw [matrixMutation_apply_of_ne (by simpa using hi) hj, key, Function.Embedding.refl_apply]
  have ha := posPart_sub_negPart (s.exchangeMatrix i k)
  have hb := posPart_sub_negPart (s.exchangeMatrix k j)
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp only [Units.val_one, one_mul, posPart_neg]
    linear_combination -(s.exchangeMatrix i k)⁺ * hb - (s.exchangeMatrix k j)⁻ * ha
  · simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, neg_neg, posPart_neg]
    linear_combination -(s.exchangeMatrix i k)⁻ * hb - (s.exchangeMatrix k j)⁺ * ha

/-- Mutations in the same direction with opposite signs are mutually inverse. -/
@[simp]
theorem mutation_mutation_neg : (s.mutation k σ).mutation k (-σ) = s := by
  refine LatticeSeed.ext (funext fun i ↦ ?_) rfl
  obtain rfl | hi := eq_or_ne i k
  · simp
  rw [mutation_vec_of_ne _ _ _ hi, exchangeMatrix_mutation_apply_right_self,
    mutation_vec_of_ne _ _ _ hi, mutation_vec_self]
  simp

/-- Mutation in a fixed direction and with a fixed sign is a bijection on lattice seeds. -/
theorem mutation_bijective : Function.Bijective fun s : d.LatticeSeed K ↦ s.mutation k σ :=
  Function.bijective_iff_has_inverse.mpr ⟨fun s ↦ s.mutation k (-σ),
    fun s ↦ s.mutation_mutation_neg k σ, fun s ↦ by simpa using s.mutation_mutation_neg k (-σ)⟩

end Mutation

section Map

variable {N₂ : Type*} [AddCommGroup N₂] [Module.Finite ℤ N₂] [Module.Free ℤ N₂]
  {d₂ : SkewLatticeDatum N₂}

/-- The image of a lattice seed under a morphism of skew lattice data. -/
def map (f : d.Hom d₂) : d₂.LatticeSeed K where
  vec k := ⟨f (s.vec k), f.map_unfrozen (s.vec k).property⟩
  weight := s.weight
  weight_pos := s.weight_pos
  weight_smul_mem k := by
    rw [← map_nsmul]
    exact f.map_dualSublattice (s.weight_smul_mem k)

variable (f : d.Hom d₂)

/-- The vectors of the image seed are the images of the vectors. -/
@[simp]
theorem coe_map_vec (k : K) : ((s.map f).vec k : N₂) = f (s.vec k) :=
  (rfl)

/-- The image seed has the same weights. -/
@[simp]
theorem map_weight : (s.map f).weight = s.weight :=
  (rfl)

/-- Morphisms of skew lattice data preserve exchange matrices. -/
@[simp]
theorem exchangeMatrix_map : (s.map f).exchangeMatrix = s.exchangeMatrix := by
  ext i j
  apply Int.cast_injective (α := ℚ)
  simp

/-- Mapping along the identity morphism is the identity. -/
@[simp]
theorem map_id : s.map (Hom.id d) = s :=
  LatticeSeed.ext (funext fun _ ↦ Subtype.ext (Hom.id_apply d _)) rfl

/-- Mapping along a composite is mapping along each morphism in turn. -/
theorem map_comp {N₃ : Type*} [AddCommGroup N₃] [Module.Finite ℤ N₃] [Module.Free ℤ N₃]
    {d₃ : SkewLatticeDatum N₃} (g : d₂.Hom d₃) : s.map (g.comp f) = (s.map f).map g :=
  LatticeSeed.ext (funext fun _ ↦ Subtype.ext (Hom.comp_apply g f _)) rfl

/-- Mutation commutes with morphisms of skew lattice data. -/
theorem map_mutation [DecidableEq K] (k : K) (σ : ℤˣ) :
    (s.mutation k σ).map f = (s.map f).mutation k σ := by
  refine LatticeSeed.ext (funext fun i ↦ Subtype.ext ?_) rfl
  obtain rfl | hi := eq_or_ne i k
  · simp
  simp [mutation_vec_of_ne _ _ _ hi]

end Map

/-- An integer multiple of a weighted vector `d_k e_k` lies in `N°`. -/
theorem mul_weight_smul_mem (c : ℤ) (k : K) :
    (c * s.weight k) • (s.vec k : N) ∈ d.dualSublattice := by
  rw [mul_smul]
  exact d.dualSublattice.smul_mem c (s.intCast_weight_smul_mem k)

/-- Mutating twice in direction `k` with the same sign `σ` is the image of the seed under the
transvection `n ↦ n + σ {n, e_k} d_k e_k` of the fixed skew lattice datum. -/
theorem mutation_mutation_eq_map_transvection [DecidableEq K] (k : K) (σ : ℤˣ) :
    (s.mutation k σ).mutation k σ =
      s.map (d.transvection (s.vec k) (σ * s.weight k) (s.mul_weight_smul_mem σ k)).toHom := by
  refine LatticeSeed.ext (funext fun i ↦ Subtype.ext ?_) rfl
  obtain rfl | hi := eq_or_ne i k
  · simp
  have ha : (((σ : ℤ) * s.exchangeMatrix i k : ℤ) : ℚ) =
      (((σ : ℤ) * s.weight k : ℤ) : ℚ) * d.form (s.vec i) (s.vec k) := by
    push_cast
    rw [intCast_exchangeMatrix_apply]
    ring
  have hc : ((σ : ℤ) * s.exchangeMatrix i k) • (s.vec k : N) =
      ((σ : ℤ) * s.exchangeMatrix i k)⁺ • (s.vec k : N) -
        ((σ : ℤ) * -s.exchangeMatrix i k)⁺ • (s.vec k : N) := by
    rw [← sub_smul, mul_neg, posPart_neg, posPart_sub_negPart]
  rw [mutation_vec_of_ne _ _ _ hi, exchangeMatrix_mutation_apply_right_self,
    mutation_vec_of_ne _ _ _ hi, mutation_vec_self, coe_map_vec, Equiv.toHom_apply,
    transvection_apply_of_intCast_eq _ _ _ _ _ ha, hc]
  simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_neg, smul_neg]
  abel

section Iso

variable {N₁ N₂ N₃ : Type*}
  [AddCommGroup N₁] [Module.Finite ℤ N₁] [Module.Free ℤ N₁]
  [AddCommGroup N₂] [Module.Finite ℤ N₂] [Module.Free ℤ N₂]
  [AddCommGroup N₃] [Module.Finite ℤ N₃] [Module.Free ℤ N₃]
  {d₁ : SkewLatticeDatum N₁} {d₂ : SkewLatticeDatum N₂} {d₃ : SkewLatticeDatum N₃}
  {K₁ K₂ K₃ : Type*}

/-- An *isomorphism of lattice seeds*: an isomorphism of skew lattice data together with a
relabelling of the index types carrying the mutable vectors and their weights to their
counterparts. -/
structure Iso (s₁ : d₁.LatticeSeed K₁) (s₂ : d₂.LatticeSeed K₂) where
  /-- The isomorphism of the underlying skew lattice data. -/
  datumEquiv : d₁.Equiv d₂
  /-- The relabelling of the mutable indices. -/
  relabel : K₁ ≃ K₂
  /-- The datum isomorphism carries each mutable vector to the relabelled one. -/
  apply_vec : ∀ k, datumEquiv (s₁.vec k : N₁) = s₂.vec (relabel k)
  /-- The relabelling preserves weights. -/
  weight_relabel : ∀ k, s₂.weight (relabel k) = s₁.weight k

namespace Iso

variable {s₁ : d₁.LatticeSeed K₁} {s₂ : d₂.LatticeSeed K₂} {s₃ : d₃.LatticeSeed K₃}

/-- Two seed isomorphisms are equal if their datum isomorphisms and relabellings agree. -/
@[ext]
theorem ext {f g : s₁.Iso s₂} (he : f.datumEquiv = g.datumEquiv) (hr : f.relabel = g.relabel) :
    f = g := by
  cases f
  cases g
  cases he
  cases hr
  rfl

/-- The identity isomorphism of a lattice seed. -/
def refl (s : d₁.LatticeSeed K₁) : s.Iso s where
  datumEquiv := SkewLatticeDatum.Equiv.refl d₁
  relabel := _root_.Equiv.refl K₁
  apply_vec _ := SkewLatticeDatum.Equiv.refl_apply d₁ _
  weight_relabel _ := rfl

/-- The datum isomorphism of the identity seed isomorphism is the identity. -/
@[simp]
theorem refl_datumEquiv (s : d₁.LatticeSeed K₁) :
    (refl s).datumEquiv = SkewLatticeDatum.Equiv.refl d₁ :=
  (rfl)

/-- The relabelling of the identity seed isomorphism is the identity. -/
@[simp]
theorem refl_relabel (s : d₁.LatticeSeed K₁) : (refl s).relabel = _root_.Equiv.refl K₁ :=
  (rfl)

/-- The inverse of a seed isomorphism. -/
def symm (f : s₁.Iso s₂) : s₂.Iso s₁ where
  datumEquiv := f.datumEquiv.symm
  relabel := f.relabel.symm
  apply_vec k := by
    rw [← f.relabel.apply_symm_apply k, ← f.apply_vec, Equiv.symm_apply_apply,
      _root_.Equiv.symm_apply_apply]
  weight_relabel k := by
    rw [← f.weight_relabel (f.relabel.symm k), _root_.Equiv.apply_symm_apply]

/-- The datum isomorphism of the inverse is the inverse datum isomorphism. -/
@[simp]
theorem symm_datumEquiv (f : s₁.Iso s₂) : f.symm.datumEquiv = f.datumEquiv.symm :=
  (rfl)

/-- The relabelling of the inverse is the inverse relabelling. -/
@[simp]
theorem symm_relabel (f : s₁.Iso s₂) : f.symm.relabel = f.relabel.symm :=
  (rfl)

/-- The composite of two seed isomorphisms. -/
def trans (f : s₁.Iso s₂) (g : s₂.Iso s₃) : s₁.Iso s₃ where
  datumEquiv := f.datumEquiv.trans g.datumEquiv
  relabel := f.relabel.trans g.relabel
  apply_vec k := by
    rw [Equiv.trans_apply, f.apply_vec, g.apply_vec, _root_.Equiv.trans_apply]
  weight_relabel k := by
    rw [_root_.Equiv.trans_apply, g.weight_relabel, f.weight_relabel]

/-- The datum isomorphism of a composite is the composite of the datum isomorphisms. -/
@[simp]
theorem trans_datumEquiv (f : s₁.Iso s₂) (g : s₂.Iso s₃) :
    (f.trans g).datumEquiv = f.datumEquiv.trans g.datumEquiv :=
  (rfl)

/-- The relabelling of a composite is the composite of the relabellings. -/
@[simp]
theorem trans_relabel (f : s₁.Iso s₂) (g : s₂.Iso s₃) :
    (f.trans g).relabel = f.relabel.trans g.relabel :=
  (rfl)

/-- Seed isomorphisms preserve exchange matrices, up to the relabelling. -/
theorem exchangeMatrix_relabel (f : s₁.Iso s₂) (i j : K₁) :
    s₂.exchangeMatrix (f.relabel i) (f.relabel j) = s₁.exchangeMatrix i j := by
  apply Int.cast_injective (α := ℚ)
  simp only [intCast_exchangeMatrix_apply, ← f.apply_vec, Equiv.form_apply_apply,
    f.weight_relabel]

/-- A seed isomorphism induces an isomorphism between the seeds mutated in corresponding
directions with the same sign. -/
def mutation [DecidableEq K₁] [DecidableEq K₂] (f : s₁.Iso s₂) (k : K₁) (σ : ℤˣ) :
    (s₁.mutation k σ).Iso (s₂.mutation (f.relabel k) σ) where
  datumEquiv := f.datumEquiv
  relabel := f.relabel
  apply_vec i := by
    obtain rfl | hi := eq_or_ne i k
    · simp [f.apply_vec]
    rw [mutation_vec_of_ne _ _ _ hi, mutation_vec_of_ne _ _ _ (f.relabel.injective.ne hi),
      f.exchangeMatrix_relabel]
    simp [f.apply_vec]
  weight_relabel := f.weight_relabel

/-- The datum isomorphism of a mutated seed isomorphism is unchanged. -/
@[simp]
theorem mutation_datumEquiv [DecidableEq K₁] [DecidableEq K₂] (f : s₁.Iso s₂) (k : K₁) (σ : ℤˣ) :
    (f.mutation k σ).datumEquiv = f.datumEquiv :=
  (rfl)

/-- The relabelling of a mutated seed isomorphism is unchanged. -/
@[simp]
theorem mutation_relabel [DecidableEq K₁] [DecidableEq K₂] (f : s₁.Iso s₂) (k : K₁) (σ : ℤˣ) :
    (f.mutation k σ).relabel = f.relabel :=
  (rfl)

end Iso

/-- A lattice seed is isomorphic to its image under an isomorphism of skew lattice data. -/
def isoMap (s : d₁.LatticeSeed K₁) (e : d₁.Equiv d₂) : s.Iso (s.map e.toHom) where
  datumEquiv := e
  relabel := _root_.Equiv.refl K₁
  apply_vec _ := (e.toHom_apply _).symm
  weight_relabel _ := rfl

/-- The datum isomorphism of `isoMap` is the given datum isomorphism. -/
@[simp]
theorem isoMap_datumEquiv (s : d₁.LatticeSeed K₁) (e : d₁.Equiv d₂) :
    (s.isoMap e).datumEquiv = e :=
  (rfl)

/-- The relabelling of `isoMap` is the identity. -/
@[simp]
theorem isoMap_relabel (s : d₁.LatticeSeed K₁) (e : d₁.Equiv d₂) :
    (s.isoMap e).relabel = _root_.Equiv.refl K₁ :=
  (rfl)

end Iso

end LatticeSeed

end TauCeti.SkewLatticeDatum
