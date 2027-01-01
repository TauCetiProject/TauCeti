/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scheme
public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.LinearAlgebra.SymmetricAlgebra.RankOne
import TauCeti.Algebra.Bialgebra.Primitive
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# The additive group is unipotent

Let `R` be a commutative ring and let `R[x] = SymmetricAlgebra R R` be the coordinate Hopf
algebra of the additive group `𝔾ₐ`, with primitive generator `x = ι(1)`. This file proves that
**every point of `𝔾ₐ` is unipotent**: for every commutative `R`-algebra `A`, every point
`g : R[x] →ₐ[R] A` acts on the scalar extension of every finitely generated comodule by an
automorphism whose difference from the identity is nilpotent. Over a field this says that `𝔾ₐ`
acts unipotently in every finite-dimensional representation, which is the geometric definition of
a unipotent group; together with the smoothness of `R[x]` it exhibits `𝔾ₐ` as a smooth unipotent
affine algebraic group.

The proof is the classical divided-power argument. The monomials `xⁿ` form a basis of `R[x]`
(`monomialBasis`), so the coaction of a comodule `V` can be written `ρ v = ∑ₙ Nₙ v ⊗ xⁿ` for a
family of endomorphisms `Nₙ` of `V` (`coactComponent`), only finitely many of which are nonzero
on any given vector. The counit axiom says `N₀ = id`, and coassociativity, combined with the
binomial expansion `Δ(xⁿ) = ∑ₖ (n choose k) xᵏ ⊗ xⁿ⁻ᵏ` of the primitive generator, says that
`Nᵢ ∘ Nⱼ = (i + j choose i) Nᵢ₊ⱼ`. A point `g` then acts by `a ⊗ v ↦ ∑ᵢ a (g x)ⁱ ⊗ Nᵢ v`, so its
difference from the identity involves only the components of positive index. Filtering `V` by the
submodules `Vₚ` on which every `Nᵢ` with `i > p` vanishes (`coactFiltration`), that difference
carries `Vₚ` into `Vₚ₋₁` and annihilates `V₀`; since a finitely generated comodule is `V_d` for
some `d`, the `(d + 1)`-st power of the difference vanishes.

## Main definitions

* `TauCeti.AdditiveGroup.monomialBasis`: the monomials `xⁿ` as a basis of `R[x]`, with
  `TauCeti.AdditiveGroup.coeff` its coordinate functionals, which commute with base change
  (`TauCeti.AdditiveGroup.coeff_gaScalarTensorBialgEquiv_tmul`).
* `TauCeti.AdditiveGroup.coactComponent`: the `n`-th divided-power component `Nₙ` of the coaction
  of an `R[x]`-comodule, and `TauCeti.AdditiveGroup.coactDecomposition` the family of all of them.
* `TauCeti.AdditiveGroup.coactFiltration`: the divided-power filtration of an `R[x]`-comodule.

## Main results

* `BialgHom.eq_unitBialgHom_comp_counitBialgHom_iff_coeff_eq_zero`: a homomorphism `𝔾ₐ → G` is
  trivial exactly when all its coefficients in positive degrees vanish.
* `BialgHom.exists_coeff_ne_zero_and_forall_lt`: the lowest positive degree of a nontrivial
  homomorphism `𝔾ₐ → G`.
* `TauCeti.AdditiveGroup.coactComponent_coactComponent`: the divided-power components compose by
  the binomial rule `Nᵢ ∘ Nⱼ = (i + j choose i) Nᵢ₊ⱼ`.
* `TauCeti.AdditiveGroup.exists_coactFiltration_eq_top`: the filtration of a finitely generated
  comodule is exhausted at a finite stage.
* `TauCeti.AdditiveGroup.exists_ne_zero_coact_eq_tmul_one`: **Kolchin's theorem for `𝔾ₐ`**, every
  nonzero comodule over `R[x]` contains a nonzero fixed vector.
* `TauCeti.AdditiveGroup.isNilpotent_endOfPoint_sub_one` and
  `TauCeti.AdditiveGroup.isUnipotentPoint`: **every point of `𝔾ₐ` is unipotent.**
* `TauCeti.AdditiveGroup.smoothUnipotentCommHopfAlgProperty_coordinateHopfAlgebra`: **`𝔾ₐ` over a
  field is a smooth unipotent affine group**, together with the geometric-point form
  `TauCeti.AdditiveGroup.geometricallyUnipotentPointsCommHopfAlgProperty_coordinateHopfAlgebra`.
* `TauCeti.AdditiveGroup.unipotentCommHopfAlgProperty_coordinateHopfAlgebra`: **`𝔾ₐ` over a field
  is unipotent** in the comodule sense, every nonzero representation having a nonzero fixed vector.

## Implementation notes

The component calculations reuse the coefficient-functional API in
`TauCeti.Algebra.Coalgebra.Comodule.Basic`. The same API underlies the weight decomposition of a
comodule over a monoid algebra. The coalgebra-specific calculations differ: group-like basis
elements give orthogonal idempotents there, while the primitive generator here gives the binomial
composition rule and hence a filtration rather than a splitting.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2 and I.7.8.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §8.3.
* T. A. Springer, *Linear Algebraic Groups*, §2.4.
-/

public section

open Module SymmetricAlgebra
open scoped TensorProduct

namespace TauCeti

namespace AdditiveGroup

universe u v w

section MonomialBasis

variable (R : Type u) [CommSemiring R]

/-- **The monomials `xⁿ` in the coordinate `x = ι(1)` form a basis of the coordinate algebra
`R[x] = SymmetricAlgebra R R` of the additive group.** -/
noncomputable def monomialBasis : Basis ℕ R (SymmetricAlgebra R R) :=
  (Basis.symmetricAlgebra (Basis.singleton Unit R)).reindex (Finsupp.uniqueEquiv ())

@[simp]
theorem monomialBasis_apply (n : ℕ) :
    monomialBasis R n = (ι R R 1 : SymmetricAlgebra R R) ^ n := by
  rw [monomialBasis, Basis.reindex_apply]
  rw [Finsupp.uniqueEquiv_symm_apply]
  rw [Basis.symmetricAlgebra, Basis.map_apply]
  simp only [MvPolynomial.coe_basisMonomials, AlgEquiv.toLinearEquiv_apply,
    ← MvPolynomial.X_pow_eq_monomial, map_pow, SymmetricAlgebra.equivMvPolynomial_symm_X,
    Basis.singleton_apply]

/-- The `n`-th coefficient functional of the coordinate algebra of `𝔾ₐ`: the coefficient of the
monomial `xⁿ`. -/
noncomputable def coeff (n : ℕ) : SymmetricAlgebra R R →ₗ[R] R :=
  (monomialBasis R).coord n

/-- The `n`-th coefficient functional is the `n`-th coordinate of the basis of monomials. -/
theorem coeff_eq_coord (n : ℕ) : coeff R n = (monomialBasis R).coord n := (rfl)

@[simp]
theorem coeff_pow (m n : ℕ) :
    coeff R n ((ι R R 1 : SymmetricAlgebra R R) ^ m) = if m = n then 1 else 0 := by
  rw [coeff, ← monomialBasis_apply R m, Basis.coord_apply, Basis.repr_self_apply]

/-- The coefficient of `x⁰` is the counit. -/
theorem coeff_zero_eq_counit :
    coeff R 0 = Coalgebra.counit (R := R) (A := SymmetricAlgebra R R) := by
  refine (monomialBasis R).ext fun n => ?_
  rw [monomialBasis_apply, coeff_pow]
  rw [← Bialgebra.counitAlgHom_apply, map_pow]
  simp only [Bialgebra.counitAlgHom_apply, SymmetricAlgebra.counit_ι]
  cases n <;> simp

/-- Under the identification `SymmetricAlgebra.equivPolynomial` of the coordinate algebra of `𝔾ₐ`
with the polynomial algebra, the `n`-th coefficient functional is the coefficient of `Xⁿ`. -/
theorem coeff_equivPolynomial (n : ℕ) (a : SymmetricAlgebra R R) :
    (equivPolynomial a).coeff n = coeff R n a := by
  have h : Polynomial.lcoeff R n ∘ₗ (equivPolynomial (R := R)).toLinearMap = coeff R n :=
    (monomialBasis R).ext fun m ↦ by simp [Polynomial.coeff_X_pow, eq_comm]
  exact congr($h a)

/-- **The coefficients of a product in the coordinate algebra of `𝔾ₐ`**: the coefficient of `xⁿ`
in `a * b` is the sum of the products of the coefficient of `xⁱ` in `a` with the coefficient of
`xʲ` in `b`, over `i + j = n`. -/
theorem coeff_mul (n : ℕ) (a b : SymmetricAlgebra R R) :
    coeff R n (a * b) = ∑ ij ∈ Finset.antidiagonal n, coeff R ij.fst a * coeff R ij.snd b := by
  simp_rw [← coeff_equivPolynomial, map_mul, Polynomial.coeff_mul]

/-- **The coefficient functionals commute with base change**: under the identification of
`K ⊗[R] O(𝔾ₐ)` with the coordinate algebra of `𝔾ₐ` over `K`, the `n`-th coefficient of `c ⊗ a` is
`c` times the image in `K` of the `n`-th coefficient of `a`. -/
@[simp]
theorem coeff_gaScalarTensorBialgEquiv_tmul {K : Type*} [CommSemiring K] [Algebra R K] (n : ℕ)
    (c : K) (a : SymmetricAlgebra R R) :
    coeff K n (gaScalarTensorBialgEquiv (k := R) (K := K) (c ⊗ₜ a)) =
      c * algebraMap R K (coeff R n a) := by
  have h := Module.Basis.repr_map_eq_of_map_basis ((monomialBasis R).baseChange K) (monomialBasis K)
    (gaScalarTensorBialgEquiv (k := R) (K := K)) (fun m ↦ ?_) (c ⊗ₜ a)
  · rw [coeff_eq_coord, coeff_eq_coord, Basis.coord_apply, Basis.coord_apply, h,
      Basis.baseChange_repr_tmul, Algebra.smul_def, mul_comm]
  · rw [Basis.baseChange_apply, monomialBasis_apply R, ← one_pow (M := K) m,
      ← Algebra.TensorProduct.tmul_pow, map_pow, gaScalarTensorBialgEquiv_tmul_ι, map_one, one_smul,
      monomialBasis_apply]

/-- The coefficients of a constant. -/
@[simp]
theorem coeff_algebraMap (n : ℕ) (r : R) :
    coeff R n (algebraMap R (SymmetricAlgebra R R) r) = if n = 0 then r else 0 := by
  rw [← coeff_equivPolynomial, AlgEquiv.commutes, Polynomial.algebraMap_eq, Polynomial.coeff_C]

/-- The coefficients of the constant `1`. -/
@[simp]
theorem coeff_one (n : ℕ) : coeff R n 1 = if n = 0 then 1 else 0 := by
  rw [← map_one (algebraMap R (SymmetricAlgebra R R)), coeff_algebraMap]

variable {R} in
/-- A homomorphism `𝔾ₐ → G` is trivial exactly when all its coefficients in positive degrees
vanish. -/
theorem _root_.BialgHom.eq_unitBialgHom_comp_counitBialgHom_iff_coeff_eq_zero {H : Type*}
    [Semiring H] [Bialgebra R H] {x : H →ₐc[R] SymmetricAlgebra R R} :
    x = (Bialgebra.unitBialgHom R _).comp (Bialgebra.counitBialgHom R H) ↔
      ∀ n ≠ 0, ∀ a, coeff R n (x a) = 0 := by
  refine ⟨fun h n hn a ↦ ?_, fun h ↦ BialgHom.ext fun a ↦ equivPolynomial.injective ?_⟩
  · rw [h, BialgHom.comp_apply, Bialgebra.counitBialgHom_apply, Bialgebra.unitBialgHom_apply,
      coeff_algebraMap, ite_eq_right hn]
  · ext n
    rw [coeff_equivPolynomial, coeff_equivPolynomial, BialgHom.comp_apply,
      Bialgebra.counitBialgHom_apply, Bialgebra.unitBialgHom_apply, coeff_algebraMap]
    split_ifs with hn
    · rw [hn, coeff_zero_eq_counit, CoalgHomClass.counit_comp_apply]
    · exact h n hn a

variable {R} in
/-- **The lowest positive degree of a nontrivial homomorphism `x : 𝔾ₐ → G`**: in some degree `n ≥ 1`
a coefficient of `x` does not vanish, and all coefficients in the positive degrees below `n`
vanish. -/
theorem _root_.BialgHom.exists_coeff_ne_zero_and_forall_lt {H : Type*} [Semiring H] [Bialgebra R H]
    {x : H →ₐc[R] SymmetricAlgebra R R}
    (hx : x ≠ (Bialgebra.unitBialgHom R _).comp (Bialgebra.counitBialgHom R H)) :
    ∃ n ≠ 0, (∃ a, coeff R n (x a) ≠ 0) ∧ ∀ m ≠ 0, m < n → ∀ a, coeff R m (x a) = 0 := by
  classical
  have hex : ∃ n ≠ 0, ∃ a, coeff R n (x a) ≠ 0 := by
    simpa only [ne_eq, BialgHom.eq_unitBialgHom_comp_counitBialgHom_iff_coeff_eq_zero, not_forall,
      exists_prop] using hx
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun m hm hlt a ↦ ?_⟩
  by_contra hc
  exact Nat.find_min hex hlt ⟨hm, a, hc⟩

/-- **The coefficient functionals are a divided-power system.** Pairing the `i`-th and `j`-th
coefficients across the comultiplication returns `(i + j choose i)` times the `(i + j)`-th
coefficient. -/
theorem coeff_comp_tensorComponent_comp_comul (i j : ℕ) :
    coeff R i ∘ₗ _root_.LinearMap.tensorComponent (coeff R j) ∘ₗ
        Coalgebra.comul (R := R) (A := SymmetricAlgebra R R) =
      ((i + j).choose i) • coeff R (i + j) := by
  refine (monomialBasis R).ext fun n => ?_
  rw [monomialBasis_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply]
  rw [TauCeti.Bialgebra.comul_pow_of_primitive _ (SymmetricAlgebra.comul_ι R R 1) n]
  simp only [coeff_pow, map_sum, map_nsmul,
    _root_.LinearMap.tensorComponent_tmul, map_smul, smul_eq_mul, coeff_pow]
  rcases eq_or_ne n (i + j) with rfl | hn
  · rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro mn _ hmn
      by_cases hmi : mn.1 = i
      · by_cases hmj : mn.2 = j
        · exact (hmn (Prod.ext hmi hmj)).elim
        · simp [hmi, hmj]
      · simp [hmi]
    · simp
  · rw [ite_eq_right hn, smul_zero]
    refine Finset.sum_eq_zero fun mn hmn => ?_
    have hmnsum : mn.1 + mn.2 = n := Finset.mem_antidiagonal.1 hmn
    rcases eq_or_ne mn.1 i with hmi | hmi
    · have : mn.2 ≠ j := fun hmj => hn (by omega)
      simp [hmi, this]
    · simp [hmi]

variable {R} in
/-- The coordinates of a tensor `t ∈ M ⊗ R[x]` in the monomial basis are its contractions with
the coefficient functionals. -/
theorem _root_.TensorProduct.equivFinsuppOfBasisRight_additiveGroupMonomialBasis_apply
    {M : Type*} [AddCommMonoid M] [Module R M] (t : M ⊗[R] SymmetricAlgebra R R) (n : ℕ) :
    TensorProduct.equivFinsuppOfBasisRight (monomialBasis R) t n =
      _root_.LinearMap.tensorComponent (coeff R n) t := by
  rw [TensorProduct.equivFinsuppOfBasisRight_apply, _root_.LinearMap.tensorComponent_def, coeff,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

variable {R} in
/-- **The coefficient functionals separate tensors**: two elements of `M ⊗ R[x]` with the same
contraction against every coefficient functional are equal. -/
theorem tensor_eq_of_forall_tensorComponent_coeff_eq {M : Type*} [AddCommMonoid M] [Module R M]
    {s t : M ⊗[R] SymmetricAlgebra R R}
    (h : ∀ n, _root_.LinearMap.tensorComponent (coeff R n) s =
      _root_.LinearMap.tensorComponent (coeff R n) t) :
    s = t :=
  (TensorProduct.equivFinsuppOfBasisRight (monomialBasis R)).injective <| Finsupp.ext fun n ↦ by
    rw [TensorProduct.equivFinsuppOfBasisRight_additiveGroupMonomialBasis_apply,
      TensorProduct.equivFinsuppOfBasisRight_additiveGroupMonomialBasis_apply, h n]

end MonomialBasis

section CoactComponent

variable (R : Type u) [CommSemiring R] (V : Type v) [AddCommMonoid V] [Module R V]
variable [Comodule R (SymmetricAlgebra R R) V]

/-- **The `n`-th divided-power component of the coaction** of a comodule over the coordinate
algebra of `𝔾ₐ`: writing the coaction as `ρ v = ∑ₙ Nₙ v ⊗ xⁿ`, this is `Nₙ`. -/
noncomputable def coactComponent (n : ℕ) : V →ₗ[R] V :=
  Comodule.coactComponent (R := R) (C := SymmetricAlgebra R R) (M := V) (coeff R n)

theorem coactComponent_apply (n : ℕ) (v : V) :
    coactComponent R V n v =
      _root_.LinearMap.tensorComponent (R := R) (M := V) (coeff R n)
        (Comodule.coact (R := R) (C := SymmetricAlgebra R R) v) :=
  by rw [coactComponent, Comodule.coactComponent_apply]

/-- The zeroth divided-power component is the identity: this is the counit axiom. -/
@[simp]
theorem coactComponent_zero : coactComponent R V 0 = LinearMap.id := by
  ext v
  rw [coactComponent_apply, coeff_zero_eq_counit, LinearMap.tensorComponent_def,
    LinearMap.comp_apply, Comodule.lTensor_counit_coact]
  simp

/-- **The divided-power components compose by the binomial rule** `Nᵢ ∘ Nⱼ = (i + j choose i)
Nᵢ₊ⱼ`. This is coassociativity of the coaction, read off in the monomial basis. -/
@[simp]
theorem coactComponent_coactComponent (i j : ℕ) (v : V) :
    coactComponent R V i (coactComponent R V j v) =
      ((i + j).choose i) • coactComponent R V (i + j) v := by
  rw [coactComponent, coactComponent, Comodule.coactComponent_coactComponent,
    coeff_comp_tensorComponent_comp_comul, Comodule.coactComponent_apply,
    map_nsmul, LinearMap.smul_apply, coactComponent_apply]

end CoactComponent

section Decomposition

variable (R : Type u) [CommSemiring R] (V : Type v) [AddCommMonoid V] [Module R V]

variable [Comodule R (SymmetricAlgebra R R) V]

/-- **The divided-power decomposition of the coaction**, as a finitely supported family: writing
`ρ v = ∑ₙ Nₙ v ⊗ xⁿ`, this collects the vectors `Nₙ v`, only finitely many of which are
nonzero. -/
noncomputable def coactDecomposition : V →ₗ[R] (ℕ →₀ V) :=
  (TensorProduct.equivFinsuppOfBasisRight (monomialBasis R)).toLinearMap ∘ₗ
    Comodule.coact (R := R) (C := SymmetricAlgebra R R)

@[simp]
theorem coactDecomposition_apply (v : V) (n : ℕ) :
    coactDecomposition R V v n = coactComponent R V n v := by
  rw [coactDecomposition, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.equivFinsuppOfBasisRight_additiveGroupMonomialBasis_apply, coactComponent_apply]

/-- The coaction is recovered from its divided-power components: `ρ v = ∑ₙ Nₙ v ⊗ xⁿ`. -/
theorem coact_eq_sum (v : V) :
    Comodule.coact (R := R) (C := SymmetricAlgebra R R) v =
      (coactDecomposition R V v).sum fun i w =>
        w ⊗ₜ[R] ((ι R R 1 : SymmetricAlgebra R R) ^ i) := by
  conv_lhs => rw [← (TensorProduct.equivFinsuppOfBasisRight
    (monomialBasis R)).symm_apply_apply (Comodule.coact (R := R) (C := SymmetricAlgebra R R) v)]
  simp only [coactDecomposition, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.equivFinsuppOfBasisRight_symm_apply]
  exact Finsupp.sum_congr fun i _ => by rw [monomialBasis_apply]

end Decomposition

section Filtration

variable (R : Type u) [CommSemiring R] (V : Type v) [AddCommMonoid V] [Module R V]
variable [Comodule R (SymmetricAlgebra R R) V]

/-- **The divided-power filtration of a `𝔾ₐ`-comodule**: the `p`-th step consists of the vectors
whose divided-power components above `p` all vanish. Equivalently, it is the preimage under the
coaction of `V ⊗ (R ⊕ Rx ⊕ ⋯ ⊕ Rxᵖ)`. -/
noncomputable def coactFiltration (p : ℕ) : Submodule R V :=
  ⨅ i ∈ Set.Ioi p, LinearMap.ker (coactComponent R V i)

variable {V}

@[simp]
theorem mem_coactFiltration {p : ℕ} {v : V} :
    v ∈ coactFiltration R V p ↔ ∀ i, p < i → coactComponent R V i v = 0 := by
  simp [coactFiltration]

variable (V)

/-- The filtration is monotone. -/
theorem coactFiltration_mono {p q : ℕ} (h : p ≤ q) :
    coactFiltration R V p ≤ coactFiltration R V q := fun _v hv =>
  (mem_coactFiltration R).2 fun i hi => (mem_coactFiltration R).1 hv i (lt_of_le_of_lt h hi)

/-- The positive divided-power components lower the filtration by one step. -/
theorem coactComponent_mem_coactFiltration {p i : ℕ} (hi : 0 < i) {v : V}
    (hv : v ∈ coactFiltration R V (p + 1)) :
    coactComponent R V i v ∈ coactFiltration R V p := by
  rw [mem_coactFiltration]
  intro j hj
  rw [coactComponent_coactComponent, (mem_coactFiltration R).1 hv (j + i) (by omega), smul_zero]

/-- **The divided-power filtration of a finitely generated comodule is exhaustive.** Each vector
has only finitely many nonzero divided-power components, and finitely many generators bound them
all at once. -/
theorem exists_coactFiltration_eq_top [Module.Finite R V] :
    ∃ d : ℕ, coactFiltration R V d = ⊤ := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := V)
  refine ⟨s.sup fun v => (coactDecomposition R V v).support.sup id, ?_⟩
  rw [eq_top_iff, ← hs, Submodule.span_le]
  intro v hv
  rw [SetLike.mem_coe, mem_coactFiltration]
  intro i hi
  rw [← coactDecomposition_apply]
  refine Finsupp.notMem_support_iff.1 fun hmem => absurd (Finset.le_sup (f := id) hmem) ?_
  exact not_le.2 (lt_of_le_of_lt (Finset.le_sup (f := fun v =>
    (coactDecomposition R V v).support.sup id) hv) hi)

end Filtration

section FixedVector

variable (R : Type u) [CommSemiring R] (V : Type v) [AddCommMonoid V] [Module R V]
variable [Comodule R (SymmetricAlgebra R R) V]

variable {V}

/-- The zeroth step of the divided-power filtration is the set of fixed vectors: a vector has
coaction `v ↦ v ⊗ 1` exactly when all its positive divided-power components vanish. -/
theorem mem_coactFiltration_zero_iff {v : V} :
    v ∈ coactFiltration R V 0 ↔
      Comodule.coact (R := R) (C := SymmetricAlgebra R R) v =
        v ⊗ₜ[R] (1 : SymmetricAlgebra R R) := by
  rw [mem_coactFiltration]
  refine ⟨fun hv => ?_, fun hv i hi => ?_⟩
  · rw [coact_eq_sum, Finsupp.sum_eq_single (g := fun i w =>
        w ⊗ₜ[R] ((ι R R 1 : SymmetricAlgebra R R) ^ i)) 0 (fun i hmem hi => absurd
      ((coactDecomposition_apply R V v i).trans (hv i (Nat.pos_of_ne_zero hi))) hmem)
      fun _ => TensorProduct.zero_tmul _ _]
    rw [coactDecomposition_apply, coactComponent_zero, LinearMap.id_apply, pow_zero]
  · rw [coactComponent_apply, hv, _root_.LinearMap.tensorComponent_tmul,
      coeff_one, ite_eq_right (by omega), zero_smul]

/-- **Kolchin's theorem for `𝔾ₐ`**: every nonzero vector of a comodule over the coordinate
algebra of the additive group produces a nonzero fixed vector, over an arbitrary base and with no
finiteness hypothesis. The witness is the top nonvanishing divided-power component `Nᵢ v`: by the
binomial composition rule each further component of it is a component of `v` of strictly larger
index, which vanishes by maximality. -/
theorem exists_ne_zero_coact_eq_tmul_one {v : V} (hv : v ≠ 0) :
    ∃ w : V, w ≠ 0 ∧ Comodule.coact (R := R) (C := SymmetricAlgebra R R) w =
      w ⊗ₜ[R] (1 : SymmetricAlgebra R R) := by
  have hzero : (0 : ℕ) ∈ (coactDecomposition R V v).support := by
    rw [Finsupp.mem_support_iff, coactDecomposition_apply, coactComponent_zero,
      LinearMap.id_apply]
    exact hv
  set i := (coactDecomposition R V v).support.max' ⟨0, hzero⟩ with hi
  have hiv : coactComponent R V i v ≠ 0 := by
    have hmem := (coactDecomposition R V v).support.max'_mem ⟨0, hzero⟩
    rwa [← hi, Finsupp.mem_support_iff, coactDecomposition_apply] at hmem
  refine ⟨coactComponent R V i v, hiv, (mem_coactFiltration_zero_iff R).1 ?_⟩
  rw [mem_coactFiltration]
  intro j hj
  rw [coactComponent_coactComponent]
  have hvanish : coactComponent R V (j + i) v = 0 := by
    by_contra hne
    have hmem : j + i ∈ (coactDecomposition R V v).support := by
      rw [Finsupp.mem_support_iff, coactDecomposition_apply]
      exact hne
    have hle := (coactDecomposition R V v).support.le_max' _ hmem
    omega
  rw [hvanish, smul_zero]

end FixedVector

section ActionExpansion

variable (R : Type u) [CommSemiring R] (V : Type v) [AddCommMonoid V] [Module R V]
variable [Comodule R (SymmetricAlgebra R R) V]
variable {A : Type w} [CommSemiring A] [Algebra R A]

/-- **A point of `𝔾ₐ` acts through the divided-power components of the coaction.** A point with
parameter `g x` sends `a ⊗ v` to `∑ᵢ a (g x)ⁱ ⊗ Nᵢ v`. -/
theorem endOfPoint_tmul_eq_sum (g : SymmetricAlgebra R R →ₐ[R] A) (a : A) (v : V) :
    Comodule.endOfPoint V g (a ⊗ₜ[R] v) =
      (coactDecomposition R V v).sum fun i w =>
        (a * g (ι R R 1) ^ i) ⊗ₜ[R] w := by
  rw [Comodule.endOfPoint_tmul, coact_eq_sum, map_finsuppSum, map_finsuppSum, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_pow, TensorProduct.comm_tmul,
    TensorProduct.smul_tmul', smul_eq_mul]

end ActionExpansion

section Nilpotent

variable (R : Type u) [CommRing R] (V : Type v) [AddCommMonoid V] [Module R V]
variable [Comodule R (SymmetricAlgebra R R) V]
variable {A : Type w} [CommRing A] [Algebra R A]

/-- The action of a point, minus the identity, involves only the positive divided-power
components. -/
theorem endOfPoint_sub_one_tmul (g : SymmetricAlgebra R R →ₐ[R] A) (a : A) (v : V) :
    (Comodule.endOfPoint V g - 1) (a ⊗ₜ[R] v) =
      ∑ i ∈ (coactDecomposition R V v).support.erase 0,
        (a * g (ι R R 1) ^ i) ⊗ₜ[R] coactComponent R V i v := by
  have hsum : (coactDecomposition R V v).sum
      (fun i w => (a * g (ι R R 1) ^ i) ⊗ₜ[R] w) =
      ∑ i ∈ insert 0 (coactDecomposition R V v).support,
        (a * g (ι R R 1) ^ i) ⊗ₜ[R] coactDecomposition R V v i :=
    Finsupp.sum_of_support_subset _ (Finset.subset_insert _ _) _ fun i _ =>
      TensorProduct.tmul_zero _ _
  rw [LinearMap.sub_apply, one_apply_eq_self, endOfPoint_tmul_eq_sum, hsum,
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self 0 _), Finset.erase_insert_eq_erase]
  simp only [coactDecomposition_apply, coactComponent_zero, LinearMap.id_coe, id_eq, pow_zero,
    mul_one, add_sub_cancel_left]

/-- A point acts as the identity on the bottom step of the filtration. -/
theorem endOfPoint_sub_one_tmul_eq_zero (g : SymmetricAlgebra R R →ₐ[R] A) (a : A) {v : V}
    (hv : v ∈ coactFiltration R V 0) :
    (Comodule.endOfPoint V g - 1) (a ⊗ₜ[R] v) = 0 := by
  rw [endOfPoint_sub_one_tmul]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [(mem_coactFiltration R).1 hv i (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hi)),
    TensorProduct.tmul_zero]

/-- A point moves the base change of one step of the filtration into the base change of the
previous step. -/
theorem endOfPoint_sub_one_tmul_mem (g : SymmetricAlgebra R R →ₐ[R] A) (a : A) {p : ℕ} {v : V}
    (hv : v ∈ coactFiltration R V (p + 1)) :
    (Comodule.endOfPoint V g - 1) (a ⊗ₜ[R] v) ∈ (coactFiltration R V p).baseChange A := by
  rw [endOfPoint_sub_one_tmul]
  refine Submodule.sum_mem _ fun i hi => ?_
  exact Submodule.tmul_mem_baseChange_of_mem _
    (coactComponent_mem_coactFiltration R V (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hi)) hv)

/-- **The action of a point is unipotent on each step of the filtration**: on the base change of
the `p`-th step, the `(p + 1)`-st power of the action minus the identity vanishes. -/
theorem pow_endOfPoint_sub_one_apply_eq_zero (g : SymmetricAlgebra R R →ₐ[R] A) (p : ℕ)
    {z : A ⊗[R] V} (hz : z ∈ (coactFiltration R V p).baseChange A) :
    ((Comodule.endOfPoint V g - 1) ^ (p + 1)) z = 0 := by
  induction p generalizing z with
  | zero =>
    have h : (coactFiltration R V 0).baseChange A ≤
        LinearMap.ker (Comodule.endOfPoint V g - 1) := by
      rw [Submodule.baseChange_eq_span, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      exact endOfPoint_sub_one_tmul_eq_zero R V g 1 hv
    rw [pow_one]
    exact h hz
  | succ p ih =>
    have h : (coactFiltration R V (p + 1)).baseChange A ≤
        Submodule.comap (Comodule.endOfPoint V g - 1)
          ((coactFiltration R V p).baseChange A) := by
      rw [Submodule.baseChange_eq_span, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      exact endOfPoint_sub_one_tmul_mem R V g 1 hv
    rw [pow_succ, mul_apply_eq_comp]
    exact ih (h hz)

/-- **Every point of `𝔾ₐ` acts unipotently on every finitely generated comodule.** -/
theorem isNilpotent_endOfPoint_sub_one [Module.Finite R V]
    (g : SymmetricAlgebra R R →ₐ[R] A) :
    IsNilpotent (Comodule.endOfPoint V g - 1) := by
  obtain ⟨d, hd⟩ := exists_coactFiltration_eq_top R V
  refine ⟨d + 1, LinearMap.ext fun z => ?_⟩
  rw [LinearMap.zero_apply]
  refine pow_endOfPoint_sub_one_apply_eq_zero R V g d ?_
  rw [hd, Submodule.baseChange_top]
  trivial

end Nilpotent

section AffineGroup

variable (R : Type u) [CommRing R]

/-- **Every point of the additive group is unipotent.** A point of `𝔾ₐ` valued in a commutative
`R`-algebra acts on every finitely generated comodule, over a field on every finite-dimensional
representation, by a unipotent automorphism. -/
theorem isUnipotentPoint {A : Type w} [CommRing A] [Algebra R A]
    (g : WithConv (SymmetricAlgebra R R →ₐ[R] A)) :
    HopfAlgebra.IsUnipotentPoint g := by
  rw [HopfAlgebra.isUnipotentPoint_iff_forall_isNilpotent_endOfPoint_sub_one]
  exact fun M => isNilpotent_endOfPoint_sub_one R M g.ofConv

/-- **The additive group has only unipotent geometric points.** -/
theorem geometricallyUnipotentPointsCommHopfAlgProperty_coordinateHopfAlgebra
    (k : Type u) [Field k] :
    geometricallyUnipotentPointsCommHopfAlgProperty k (coordinateHopfAlgebra k) := by
  rw [geometricallyUnipotentPointsCommHopfAlgProperty_iff]
  exact fun g => isUnipotentPoint k g

/-- **The additive group `𝔾ₐ` is a smooth unipotent affine group.** -/
theorem smoothUnipotentCommHopfAlgProperty_coordinateHopfAlgebra (k : Type u) [Field k] :
    smoothUnipotentCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.of k (SymmetricAlgebra k k)) := by
  rw [smoothUnipotentCommHopfAlgProperty_iff]
  exact ⟨inferInstance, fun g => isUnipotentPoint k g⟩

/-- **The additive group is unipotent** over every field: every nonzero comodule over its
coordinate algebra `k[x]` has a nonzero fixed vector. -/
theorem unipotentCommHopfAlgProperty_coordinateHopfAlgebra (k : Type u) [Field k] :
    unipotentCommHopfAlgProperty k (coordinateHopfAlgebra k) :=
  (unipotentCommHopfAlgProperty_iff k _).mpr fun M _ _ _ _ _ => by
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    exact (Comodule.hasNonzeroFixedVector_iff (k := k)).mpr
      (exists_ne_zero_coact_eq_tmul_one k hm)

end AffineGroup

end AdditiveGroup

end TauCeti
