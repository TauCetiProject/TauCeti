/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Power
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.GroupLike
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Tower
import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.ExteriorPower
import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.BaseChange
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Weak admissibility at a generic point of the group

Let `G = Spec H` be an affine group over a field `E`, let `L / E` be a field extension with an
automorphism `σ` over `E` whose fixed field is `E` and which preserves a valuation `v` with values
in `ℤᵐ⁰`, and let `b ∈ G(L)`. Let `l` be a cocharacter of `G` over an extension `F` of `L`. This
file decides when some conjugate `g l g⁻¹`, over an extension `K` of `F`, forms a weakly admissible
pair with `b`. The conjugates of `l` define the points of its flag variety, so the question is
whether the weakly admissible locus is empty.

A point `g ∈ G(K)` is *generic* over `F` if no nonzero function on `G_F` vanishes at `g`, that is,
if the homomorphism `F ⊗ H → K` is injective. Such points exist if `G_F` is integral; then `K` can
be the function field of `G_F`. The result is that weak admissibility at a generic point is the
following condition, in which `g` does not occur:

* for every finite-dimensional representation `V` of `G`, every step `i` of the filtration defined
  by `l` which is all of `V`, and every nonzero `x ∈ L ⊗ V` with `b (σ x) = c x`, the additive
  valuation of `c` is at least `i`.

This condition is necessary at every point `g`, as one sees from the line through `x`. So if one
conjugate of `l` is weakly admissible, then so is the conjugate by each generic point.

For the converse let `P` be a stable subspace of `L ⊗ V`. Replace `V` by an exterior power and `P`
by its determinant, a line spanned by an eigenvector `x`. Let `i` be the largest step of the
filtration defined by `g l g⁻¹` which contains `x`. Because `g` is generic, the filtration defined
by `l` itself contains at step `i` all translates of `x` under `G`. These span a stable subspace,
which descends to a subrepresentation `N` of `V` over `E`, because `E` is the fixed field of `σ`. So
step `i` of the filtration of `N` is everything, and the condition applies to `x ∈ L ⊗ N`.

## Main results

* `TauCeti.Comodule.exists_eigenvector_exteriorPower`: the determinant of a stable subspace is an
  eigenvector in an exterior power.
* `TauCeti.exists_subcomodule_towerWeightFiltration_eq_top`: an eigenvector in step `i` of the
  filtration at a generic point lies in a subrepresentation on which step `i` is everything.
* `TauCeti.isWeaklyAdmissiblePair_conjCocharacter_iff_of_injective`: the criterion at a generic
  point.
* `TauCeti.IsWeaklyAdmissiblePair.conjCocharacter_of_injective`: if some conjugate of `l` is weakly
  admissible, then so is the conjugate by a generic point.
* `TauCeti.exists_isWeaklyAdmissiblePair_iff_forall_le_neg_log`: existence of a weakly admissible
  conjugate over an extension of `F` which contains the coordinate ring of `G_F`.

## References

* J.-M. Fontaine and M. Rapoport, *Existence de filtrations admissibles sur des isocristaux*,
  Bull. Soc. Math. France 133 (2005), 73–86, for `GL_n`.
* M. Rapoport and E. Viehmann, *Towards a theory of local Shimura varieties*, Münster J. Math. 7
  (2014), Proposition 3.1.
* M. Rapoport and Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141, Princeton University Press (1996), Chapter 1.
-/

public section

open Module TauCeti WithConv
open scoped TensorProduct WithZero

attribute [local instance] Comodule.baseChange Comodule.exteriorPower

namespace TauCeti

universe u

section Eigenvector

variable {E L K H V : Type*} [Field E] [Field L] [Algebra E L] [Field K] [Algebra E K]
  [Algebra L K] [IsScalarTower E L K] [CommRing H] [Bialgebra E H] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [Comodule E H V] {v : Valuation L ℤᵐ⁰} {σ : L →ₐ[E] L}
  {b : WithConv (H →ₐ[E] L)}

/-- **The determinant of a stable subspace.** Let `σ` preserve the valuation `v` and let `P` be a
subspace of `L ⊗[E] V` of dimension `r` which is stable under `b ∘ (σ ⊗ id)`. The `r`-th exterior
power of `V` has an eigenvector `x` of `b ∘ (σ ⊗ id)` with these properties: the additive valuation
of the eigenvalue is the Newton number of `P`, and for every cocharacter `l` of `G` over `K` the
vector `1 ⊗ x` lies in the step of the filtration whose index is the Hodge number of `P`. -/
theorem Comodule.exists_eigenvector_exteriorPower (hv : ∀ x, v (σ x) = v x)
    {P : Submodule L (L ⊗[E] V)} (hP : ∀ x ∈ P, semilinearEndOfPoint V σ b x ∈ P) :
    ∃ (x : L ⊗[E] ⋀[E]^(finrank L P) V) (c : L), x ≠ 0 ∧
      semilinearEndOfPoint (⋀[E]^(finrank L P) V) σ b x = c • x ∧
      LinearMap.newtonNumber (N := P) v ((semilinearEndOfPoint V σ b).restrict hP) =
        -WithZero.log (v c) ∧
      ∀ l : K ⊗[E] H →ₐc[K] LaurentPolynomial K, 1 ⊗ₜ x ∈ l.towerWeightFiltration L _
        (hodgeNumber fun i ↦ (l.towerWeightFiltration L V i).comap (P.subtype.baseChange K)) := by
  obtain ⟨p, c, hx, hc, hN⟩ := LinearMap.exists_basis_ιMulti_comp_eq_smul
    (σ := (σ : L →+* L)) hv _ hP
  refine ⟨(exteriorPower.baseChangeEquiv E V L _).symm (exteriorPower.ιMulti L _ (P.subtype ∘ p)),
    c, (LinearEquiv.map_ne_zero_iff _).2 hx, ?_, hN,
    fun l ↦ l.one_tmul_mem_towerWeightFiltration_exteriorPower p⟩
  rw [Comodule.semilinearEndOfPoint_baseChangeEquiv_symm_ιMulti, ← map_smul, ← hc]

end Eigenvector

variable {E : Type u} {L F K H : Type*} [Field E] [Field L] [Algebra E L] [Field F] [Algebra E F]
  [Algebra L F] [IsScalarTower E L F] [Field K] [Algebra E K] [Algebra L K] [IsScalarTower E L K]
  [Algebra F K] [IsScalarTower E F K] [IsScalarTower L F K] [CommRing H] [HopfAlgebra E H]
  {v : Valuation L ℤᵐ⁰} {σ : L ≃ₐ[E] L} {b : WithConv (H →ₐ[E] L)}

/-- **Translates at a generic point.** Let `l` be a cocharacter over `F`, and let `g` be a point of
`G` over `K` which is generic over `F`. If `1 ⊗ x` lies in step `i` of the filtration defined by the
conjugate of `l` by `g`, then for every functional `q` on the coordinate ring of `G` the vector
`1 ⊗ q x` lies in step `i` of the filtration defined by `l`. -/
theorem one_tmul_convolutionAction_mem_towerWeightFiltration
    (l : F ⊗[E] H →ₐc[F] LaurentPolynomial F) {g : WithConv (H →ₐ[E] K)}
    (hg : Function.Injective (AlgHom.baseChangePointsMulEquiv (K := F) g).ofConv)
    {V : Type*} [AddCommGroup V] [Module E V] [Comodule E H V] {x : L ⊗[E] V} {i : ℤ}
    (hx : 1 ⊗ₜ x ∈ (((l.baseChangeCocharacter K).comp
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv E F H K).symm.toBialgHom).conjCocharacter
        (AlgHom.baseChangePointsMulEquiv g)).towerWeightFiltration L V i)
    (q : WithConv (H →ₗ[E] E)) :
    1 ⊗ₜ (Comodule.convolutionAction (M := V) q).baseChange L x ∈
      l.towerWeightFiltration L V i := by
  have hg' : Function.Injective (AlgHom.baseChangePointsMulEquiv (K := F) g⁻¹).ofConv := by
    convert hg.comp (HopfAlgebra.antipodeAlgEquiv (R := F)).injective using 1
    ext y
    rw [map_inv, WithConv.algHom_inv_apply, Function.comp_apply, HopfAlgebra.antipodeAlgEquiv_apply]
  let φ := (IsScalarTower.toAlgHom E L F).toLinearMap.rTensor V
  have hφ : TensorProduct.AlgebraTensorModule.cancelBaseChange E F K K V (1 ⊗ₜ φ x) =
      (IsScalarTower.toAlgHom E L K).toLinearMap.rTensor V x := by
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor, one_smul,
      ← LinearMap.rTensor_comp_apply]
    congr 2
    ext a
    exact (IsScalarTower.algebraMap_apply L F K a).symm
  rw [BialgHom.one_tmul_mem_towerWeightFiltration, ← hφ,
    l.cancelBaseChange_mem_weightFiltration_conjCocharacter_iff] at hx
  have h := Comodule.convolutionAction_mem_of_endOfPoint_one_tmul_mem hg' hx
    (Comodule.baseChangeDual F q)
  rwa [Comodule.convolutionAction_baseChangeDual, ← LinearMap.rTensor_baseChange,
    ← l.one_tmul_mem_towerWeightFiltration] at h

/-- **Eigenvectors at a generic point.** Let `E` be the fixed field of `σ`, let `l` be a cocharacter
over `F`, and let `g` be a point of `G` over `K` which is generic over `F`. Let `x` in `L ⊗[E] V` be
an eigenvector of `b ∘ (σ ⊗ id)` such that `1 ⊗ x` lies in step `i` of the filtration defined by the
conjugate of `l` by `g`. Then `x` comes from a subrepresentation `N` of `V` on which step `i` of the
filtration defined by `l` is everything. -/
theorem exists_subcomodule_towerWeightFiltration_eq_top
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap E L))
    (l : F ⊗[E] H →ₐc[F] LaurentPolynomial F) {g : WithConv (H →ₐ[E] K)}
    (hg : Function.Injective (AlgHom.baseChangePointsMulEquiv (K := F) g).ofConv)
    {V : Type*} [AddCommGroup V] [Module E V] [Comodule E H V] {x : L ⊗[E] V} {c : L}
    (hx : Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b x = c • x) {i : ℤ}
    (hi : 1 ⊗ₜ x ∈ (((l.baseChangeCocharacter K).comp
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv E F H K).symm.toBialgHom).conjCocharacter
        (AlgHom.baseChangePointsMulEquiv g)).towerWeightFiltration L V i) :
    ∃ N : Subcomodule E H V, x ∈ N.toSubmodule.baseChange L ∧
      l.towerWeightFiltration L N i = ⊤ := by
  obtain ⟨N, hN⟩ := Comodule.exists_subcomodule_baseChange_eq_span_convolutionAction hσ hx
  refine ⟨N, hN ▸ Submodule.subset_span ⟨1, by simp⟩, ?_⟩
  -- step `i` for `V` contains all `1 ⊗ y` with `y` in the span of the translates of `x`
  have hU : N.toSubmodule.baseChange L ≤ ((l.towerWeightFiltration L V i).restrictScalars L).comap
      (TensorProduct.mk L F (L ⊗[E] V) 1) := by
    rw [hN, Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    exact one_tmul_convolutionAction_mem_towerWeightFiltration l hg hi q
  rw [l.towerWeightFiltration_eq_comap_of_injective N.subtype N.subtype_injective]
  refine Submodule.eq_top_iff'.2 fun z ↦ ?_
  induction z with
  | add y z hy hz => exact add_mem hy hz
  | tmul s y =>
    have hy := LinearMap.mem_range_self (N.subtype.toLinearMap.baseChange L) y
    rw [LinearMap.range_baseChange, N.range_subtype_toLinearMap] at hy
    rw [Submodule.mem_comap, LinearMap.baseChange_tmul, TensorProduct.tmul_eq_smul_one_tmul]
    exact Submodule.smul_mem _ s (hU hy)

/-- Let `l` be a cocharacter over `F`. If the eigenvectors in all representations satisfy the
condition of `TauCeti.isWeaklyAdmissiblePair_conjCocharacter_iff_of_injective`, the pairing of `l`
with every character of `G` over `E` is the additive valuation of its value at `b`. -/
private theorem apply_one_tmul_eq_T_of_forall_le_neg_log
    {l : F ⊗[E] H →ₐc[F] LaurentPolynomial F}
    (h : ∀ (V : Type u) [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Comodule E H V]
      (i : ℤ) (x : L ⊗[E] V) (c : L), l.towerWeightFiltration L V i = ⊤ → x ≠ 0 →
        Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b x = c • x → i ≤ -WithZero.log (v c))
    (χ : GroupLike E H) :
    l (1 ⊗ₜ χ.val) = .T (-WithZero.log (v (b.ofConv χ.val))) := by
  -- the representation given by `χ` bounds the pairing above, and `χ⁻¹` bounds it below
  have hle (χ : GroupLike E H) {n : ℤ} (hn : l (1 ⊗ₜ χ.val) = .T n) :
      n ≤ -WithZero.log (v (b.ofConv χ.val)) := by
    let _ : Comodule E H E := Comodule.groupLike χ
    refine h E n (1 ⊗ₜ 1) _
      ((l.hasFiltrationType_towerWeightFiltration_groupLike χ hn).eq_top fun _ ↦ le_rfl) ?_ ?_
    · simp
    · rw [Comodule.semilinearEndOfPoint_tmul, map_one, Comodule.endOfPoint_groupLike,
        LinearMap.smul_apply, LinearMap.id_apply]
  obtain ⟨n, hn⟩ := l.exists_apply_groupLike_eq_T (groupLikeBaseChange χ)
  rw [val_groupLikeBaseChange] at hn
  have h1 := hle χ hn
  have hinv : (χ⁻¹).val * χ.val = 1 := by
    rw [← GroupLike.val_mul, inv_mul_cancel, GroupLike.val_one]
  have hl : l (1 ⊗ₜ (χ⁻¹).val) * .T n = 1 := by
    rw [← hn, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, hinv, one_mul,
      ← Algebra.TensorProduct.one_def, map_one]
  have h2 := hle χ⁻¹ (n := -n) <| by
    rw [← mul_one (l _), ← LaurentPolynomial.T_zero, ← add_neg_cancel n, LaurentPolynomial.T_add,
      ← mul_assoc, hl, one_mul]
  have hb : b.ofConv (χ⁻¹).val = (b.ofConv χ.val)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, hinv, map_one])
  rw [hb, map_inv₀, WithZero.log_inv] at h2
  rw [hn, le_antisymm h1 (by omega)]

/-- **Weak admissibility at a generic point.** Let `σ` be an automorphism of `L` with fixed field
`E` which preserves the valuation `v`, let `l` be a cocharacter of `G` over `F`, and let `g` be a
point of `G` over `K` which is generic over `F`. The point `b ∈ G(L)` and the conjugate of `l` by
`g` form a weakly admissible pair if and only if, in every finite-dimensional representation `V`, an
eigenvector `x` of `b ∘ (σ ⊗ id)` with eigenvalue `c` satisfies `i ≤ v(c)` for each step `i` of the
filtration defined by `l` which is everything. Here `v` is written additively. -/
theorem isWeaklyAdmissiblePair_conjCocharacter_iff_of_injective (hv : ∀ x, v (σ x) = v x)
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap E L))
    (l : F ⊗[E] H →ₐc[F] LaurentPolynomial F) {g : WithConv (H →ₐ[E] K)}
    (hg : Function.Injective (AlgHom.baseChangePointsMulEquiv (K := F) g).ofConv) :
    IsWeaklyAdmissiblePair v (σ : L →ₐ[E] L) b (((l.baseChangeCocharacter K).comp
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv E F H K).symm.toBialgHom).conjCocharacter
        (AlgHom.baseChangePointsMulEquiv g)) ↔
      ∀ (V : Type u) [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Comodule E H V]
        (i : ℤ) (x : L ⊗[E] V) (c : L), l.towerWeightFiltration L V i = ⊤ → x ≠ 0 →
          Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b x = c • x →
            i ≤ -WithZero.log (v c) := by
  refine ⟨fun hadm V _ _ _ _ i x c hi hx hc ↦ hadm.le_neg_log_of_eq_smul hv hx hc
    (BialgHom.towerWeightFiltration_conjCocharacter_eq_top g hi ▸ Submodule.mem_top), fun h ↦ ?_⟩
  have hchar := apply_one_tmul_eq_T_of_forall_le_neg_log h
  refine isWeaklyAdmissiblePair_iff.2 fun n _ ↦
    ⟨hodgeNumber_towerWeightFiltration_eq_newtonNumber hv (fun χ ↦ ?_) _, fun P hP ↦ ?_⟩
  · have hψ := HopfAlgebra.pointConjugationAlgHom_apply_of_mem_classFunctions
      (HopfAlgebra.mem_classFunctions_of_isGroupLikeElem
        ((isGroupLikeElem_one_tmul_iff (K := K) χ.val).2 χ.isGroupLikeElem_val))
          (AlgHom.baseChangePointsMulEquiv g)
    rw [BialgHom.conjCocharacter_apply, hψ]
    simp [hchar χ]
  · obtain ⟨x, c, hx0, hΦ, hc, hw⟩ := Comodule.exists_eigenvector_exteriorPower (K := K) hv hP
    rw [hc]
    obtain ⟨N, hxN, hN⟩ := exists_subcomodule_towerWeightFiltration_eq_top hσ l hg hΦ (hw _)
    obtain ⟨y, hy⟩ : ∃ y : L ⊗[E] N, N.subtype.toLinearMap.baseChange L y = x := by
      rwa [← N.range_subtype_toLinearMap, ← LinearMap.range_baseChange] at hxN
    have hinj : Function.Injective (N.subtype.toLinearMap.baseChange L) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ N.subtype_injective
    refine h N _ y _ hN (by rintro rfl; exact hx0 (by rw [← hy, map_zero])) (hinj ?_)
    rw [Comodule.baseChange_semilinearEndOfPoint, map_smul, hy, hΦ]

/-- **The weakly admissible locus contains the generic point if it is nonempty.** Let `σ` be an
automorphism of `L` with fixed field `E` which preserves the valuation `v`, and let `l` be a
cocharacter of `G` over `F`. If the conjugate of `l` by some point `g'` of `G` over an extension
`K'` of `F` forms a weakly admissible pair with `b`, then so does its conjugate by every point `g`
which is generic over `F`. -/
theorem IsWeaklyAdmissiblePair.conjCocharacter_of_injective {K' : Type*} [Field K'] [Algebra E K']
    [Algebra L K'] [IsScalarTower E L K'] [Algebra F K'] [IsScalarTower E F K']
    {l : F ⊗[E] H →ₐc[F] LaurentPolynomial F} {g' : WithConv (H →ₐ[E] K')}
    (h : IsWeaklyAdmissiblePair v (σ : L →ₐ[E] L) b
      (((l.baseChangeCocharacter K').comp (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv
        E F H K').symm.toBialgHom).conjCocharacter (AlgHom.baseChangePointsMulEquiv g')))
    (hv : ∀ x, v (σ x) = v x) (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap E L))
    {g : WithConv (H →ₐ[E] K)}
    (hg : Function.Injective (AlgHom.baseChangePointsMulEquiv (K := F) g).ofConv) :
    IsWeaklyAdmissiblePair v (σ : L →ₐ[E] L) b (((l.baseChangeCocharacter K).comp
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv E F H K).symm.toBialgHom).conjCocharacter
        (AlgHom.baseChangePointsMulEquiv g)) :=
  (isWeaklyAdmissiblePair_conjCocharacter_iff_of_injective hv hσ l hg).2
    fun _ _ _ _ _ _ _ _ hi hx hc ↦ h.le_neg_log_of_eq_smul hv hx hc
      (BialgHom.towerWeightFiltration_conjCocharacter_eq_top g' hi ▸ Submodule.mem_top)

section FunctionField

variable [Algebra (F ⊗[E] H) K] [IsScalarTower F (F ⊗[E] H) K] [FaithfulSMul (F ⊗[E] H) K]

variable (E F K H) in
/-- A field `K` which contains the coordinate ring `F ⊗[E] H` of `G_F`, for instance its fraction
field, has a point of `G` which is generic over `F`. -/
theorem exists_injective_baseChangePointsMulEquiv :
    ∃ g : WithConv (H →ₐ[E] K),
      Function.Injective (AlgHom.baseChangePointsMulEquiv (K := F) g).ofConv := by
  refine ⟨(AlgHom.baseChangePointsMulEquiv (K := F)).symm
    (toConv (IsScalarTower.toAlgHom F (F ⊗[E] H) K)), ?_⟩
  rw [MulEquiv.apply_symm_apply]
  exact FaithfulSMul.algebraMap_injective _ _

/-- **Existence of weakly admissible conjugates.** Let `σ` be an automorphism of `L` with fixed
field `E` which preserves the valuation `v`, let `l` be a cocharacter of `G` over `F`, and let `K`
contain the coordinate ring of `G_F`. Some conjugate of `l` under `G(K)` forms a weakly admissible
pair with `b` if and only if, in every finite-dimensional representation `V`, an eigenvector `x` of
`b ∘ (σ ⊗ id)` with eigenvalue `c` satisfies `i ≤ v(c)` for each step `i` of the filtration defined
by `l` which is everything. -/
theorem exists_isWeaklyAdmissiblePair_iff_forall_le_neg_log (hv : ∀ x, v (σ x) = v x)
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap E L))
    (l : F ⊗[E] H →ₐc[F] LaurentPolynomial F) :
    (∃ g : WithConv (K ⊗[E] H →ₐ[K] K), IsWeaklyAdmissiblePair v (σ : L →ₐ[E] L) b
      (((l.baseChangeCocharacter K).comp (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv
        E F H K).symm.toBialgHom).conjCocharacter g)) ↔
      ∀ (V : Type u) [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Comodule E H V]
        (i : ℤ) (x : L ⊗[E] V) (c : L), l.towerWeightFiltration L V i = ⊤ → x ≠ 0 →
          Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b x = c • x →
            i ≤ -WithZero.log (v c) := by
  obtain ⟨g, hg⟩ := exists_injective_baseChangePointsMulEquiv E F K H
  rw [← isWeaklyAdmissiblePair_conjCocharacter_iff_of_injective hv hσ l hg]
  refine ⟨fun ⟨g', h⟩ ↦ ?_, fun h ↦ ⟨_, h⟩⟩
  obtain ⟨g', rfl⟩ := AlgHom.baseChangePointsMulEquiv.surjective g'
  exact h.conjCocharacter_of_injective hv hσ hg

end FunctionField

end TauCeti
