/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.FiniteEtale
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Surjectivity
import TauCeti.Algebra.DirectSum.Supported
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Isogenies of split reductive groups in terms of characters and roots

Let `G' → G` be a homomorphism of reductive groups over a field of characteristic zero that maps a
split maximal torus `T' = D(X')` of `G'` to a split maximal torus `T = D(X)` of `G`. It is given on
the tori by a homomorphism `p : X → X'` of character lattices. If `p` is injective and maps the
roots of `T` to roots of `T'`, then `G' → G` is dominant. If moreover the cokernel of `p` is finite,
then `G' → G` is an isogeny. No surjectivity or finiteness is assumed for `G' → G` itself.

If only the cokernel of `p` is finite, then the kernel of `G' → G` is contained in `T'`. This needs
neither a condition on the roots nor a reductive group `G`.

The proof shows that the differential `𝔤' → 𝔤` is surjective, and bijective if the cokernel is
finite.

* The tangent vectors of the tori are the additive maps from the character lattices to the base
  field `k`, and the differential restricts them along `p`. This is surjective because `k` is
  divisible. If the cokernel is finite, it is also injective because `k` is torsion-free.
* It is nonzero on the root space of `T'` for `p α`: if a nonzero root vector `x` goes to zero, then
  so does the element `h = [x, y]` of `Lie T'` in an `sl₂`-triple, and then `h` acts by zero on `x`,
  but `[h, x] = 2x`.
* The root space of `T` for `α` is a line, and it contains the image of the root space of `T'` for
  `p α`, so it is equal to this image.
* It is injective on all root spaces if it is so on `Lie T'`, as `h ≠ 0`.

A homomorphism to a connected group with surjective differential is dominant, and one with
injective differential has finite kernel. A finite normal subgroup of `G'` is central in
characteristic zero, and so it is contained in `T'`.

The differential would not be bijective for the Frobenius isogeny, so this proof is special to
characteristic zero.

## Main results

* `TauCeti.SplitMaximalTorus.injective_of_injective_of_forall_mem_nontrivialAdjointWeights`: the
  criterion for dominant homomorphisms.
* `TauCeti.SplitMaximalTorus.isIsogeny_of_injective_of_forall_mem_nontrivialAdjointWeights`: the
  criterion for isogenies.
* `TauCeti.SplitMaximalTorus.definingIdeal_le_kernelHopfIdeal_of_finite_quotient`: the torus `T'`
  contains the kernel if the cokernel of the map of characters is finite.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.16.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 23.
-/

public section

open CategoryTheory Module

namespace TauCeti.SplitMaximalTorus

universe u

section Field

open Derivation

variable {k : Type u} [Field k] [CharZero k] {H H' : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.FiniteType k H'] {r r' : ℕ} {T : SplitMaximalTorus k H r}
  {T' : SplitMaximalTorus k H' r'} {φ : H ⟶ H'}
  {p : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative (ULift.{u} (Fin r') →₀ ℤ)}

omit [Algebra.FiniteType k H] in
/-- If the differential kills a nonzero root vector `x` of `T'`, then it also kills the coroot
vector `c` of an `sl₂`-triple that contains `x`. -/
private theorem exists_mem_one_of_dualCotangentMap_eq_zero
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H'))
    {α : Multiplicative (ULift.{u} (Fin r') →₀ ℤ)} (hα : α ≠ 1)
    {x : Dual k (Bialgebra.CotangentSpace k H')}
    (hx : x ∈ adjointWeightSpace T'.coordinateMap.hom α) (hx₀ : dualCotangentMap φ.hom x = 0)
    (hne : x ≠ 0) :
    ∃ c ∈ adjointWeightSpace T'.coordinateMap.hom 1,
      c ≠ 0 ∧ dualCotangentMap φ.hom c = 0 ∧ ⁅c, x⁆ = 2 • x := by
  obtain ⟨c, hc, y, -, t⟩ := T'.exists_isSl2Triple_of_mem_adjointWeightSpace hH'
    (α := α.toAdd) (fun h0 ↦ hα (toAdd_eq_zero.mp h0)) hx hne
  exact ⟨c, hc, t.h_ne_zero, by rw [← t.lie_e_f, dualCotangentMap_lie, hx₀, zero_lie],
    t.lie_h_e_nsmul⟩

variable (h : T'.coordinateMap.hom.comp φ.hom =
    (MonoidAlgebra.mapDomainBialgHom k p).comp T.coordinateMap.hom)
include h

omit [CharZero k] in
/-- On the tangent vectors of the tori, the differential restricts the derivatives of the characters
along `p`. -/
private theorem dualCotangentMap_tangentVector_coordinateMap
    (c : (ULift.{u} (Fin r') →₀ ℤ) →ₗ[ℤ] k) :
    dualCotangentMap φ.hom
        (BialgHom.tangentVector (X := ULift.{u} (Fin r') →₀ ℤ) T'.coordinateMap.hom c) =
      BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom
        (c ∘ₗ (AddMonoidHom.toMultiplicative.symm p).toIntLinearMap) := by
  rw [BialgHom.dualCotangentMap_tangentVector, h, ← BialgHom.tangentVector_mapDomainBialgHom_comp,
    Equiv.apply_symm_apply]

omit [CharZero k] in
/-- If the differential kills a tangent vector of `T'`, then the derivatives of the characters in
the image of `p` are zero. -/
private theorem apply_eq_zero_of_dualCotangentMap_tangentVector_eq_zero
    {c : (ULift.{u} (Fin r') →₀ ℤ) →ₗ[ℤ] k}
    (hc : dualCotangentMap φ.hom
      (BialgHom.tangentVector (X := ULift.{u} (Fin r') →₀ ℤ) T'.coordinateMap.hom c) = 0)
    (α : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) : c (p α).toAdd = 0 := by
  rw [dualCotangentMap_tangentVector_coordinateMap h, map_eq_zero_iff _
    (BialgHom.tangentVector_injective (X := ULift.{u} (Fin r) →₀ ℤ) _ T.surjective)] at hc
  simpa using LinearMap.congr_fun hc α.toAdd

variable (hp : Function.Injective p)
include hp

/-- The differential maps `Lie T'` onto `Lie T`. -/
private theorem exists_dualCotangentMap_eq_of_mem_one
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {x : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ adjointWeightSpace T.coordinateMap.hom 1) :
    ∃ y, dualCotangentMap φ.hom y = x := by
  obtain ⟨c, rfl⟩ := (T.mem_adjointWeightSpace_one_iff_mem_range_tangentVector hH).mp hx
  -- As `k` is divisible, `c` extends along `p`.
  obtain ⟨c', hc'⟩ := (Module.Baer.of_isDivisibleBy k).extension_property_addMonoidHom
    (AddMonoidHom.toMultiplicative.symm p)
      (fun x y hxy ↦ by simpa [hp.eq_iff] using hxy) c.toAddMonoidHom
  have hc : c'.toIntLinearMap ∘ₗ (AddMonoidHom.toMultiplicative.symm p).toIntLinearMap = c :=
    LinearMap.ext fun x ↦ by simpa using DFunLike.congr_fun hc' x
  exact ⟨_, by rw [dualCotangentMap_tangentVector_coordinateMap h c'.toIntLinearMap, hc]⟩

/-- The differential is injective on the root space for `p α` if `α` is nontrivial. -/
private theorem eq_zero_of_mem_adjointWeightSpace_of_dualCotangentMap_eq_zero
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H'))
    {α : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)} (hα : α ≠ 1)
    {x : Dual k (Bialgebra.CotangentSpace k H')}
    (hx : x ∈ adjointWeightSpace T'.coordinateMap.hom (p α)) (hx₀ : dualCotangentMap φ.hom x = 0) :
    x = 0 := by
  by_contra hne
  -- The coroot vector of an `sl₂`-triple goes to zero, so it acts on `x` by zero.
  obtain ⟨v, hv, -, hv₀, h2⟩ := exists_mem_one_of_dualCotangentMap_eq_zero hH'
    (fun h0 ↦ hα ((map_eq_one_iff p hp).mp h0)) hx hx₀ hne
  obtain ⟨c, rfl⟩ := (T'.mem_adjointWeightSpace_one_iff_mem_range_tangentVector hH').mp hv
  rw [BialgHom.lie_tangentVector _ c (x := (p α).toAdd) hx,
    apply_eq_zero_of_dualCotangentMap_tangentVector_eq_zero h hv₀, zero_smul] at h2
  exact hne ((smul_eq_zero_iff_right two_ne_zero).mp h2.symm)

/-- The differential is surjective if `p` is injective and the roots of `T` go to roots of `T'`. -/
private theorem dualCotangentMap_surjective
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H'))
    (hroot : ∀ α ∈ nontrivialAdjointWeights T.coordinateMap.hom,
      p α ∈ nontrivialAdjointWeights T'.coordinateMap.hom) :
    Function.Surjective (dualCotangentMap φ.hom) := by
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← sup_iSup_adjointWeightSpace_eq_top T.coordinateMap.hom]
  refine sup_le (fun x hx ↦ exists_dualCotangentMap_eq_of_mem_one h hp hH hx)
    (iSup₂_le fun α hα x hx ↦ ?_)
  have hα₁ : α ≠ 1 := (mem_nontrivialAdjointWeights.mp hα).1
  obtain ⟨-, hne⟩ := mem_nontrivialAdjointWeights.mp (hroot α hα)
  obtain ⟨y, hy, hy₀⟩ := (Submodule.ne_bot_iff _).mp hne
  have hy' := φ.hom.dualCotangentMap_mem_adjointWeightSpace _ _ hy
  -- As `p` is injective, the weight space of `p α` is that of `α`.
  let := adjointComodule (R := k) (H := H)
  rw [h, adjointWeightSpace_eq_weightSpace, BialgHom.comp_toCoalgHom,
    DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp_of_injective _ _ hp,
    ← adjointWeightSpace_eq_weightSpace] at hy'
  obtain ⟨c, rfl⟩ := T.exists_smul_eq_of_mem_adjointWeightSpace hH (α := α.toAdd)
    (fun h0 ↦ hα₁ (Multiplicative.toAdd.injective h0)) hy'
    (fun h0 ↦ hy₀ (eq_zero_of_mem_adjointWeightSpace_of_dualCotangentMap_eq_zero h hp hH' hα₁ hy
      h0)) hx
  exact ⟨c • y, map_smul _ _ _⟩

/-- **A criterion for dominance.** Over a field of characteristic zero, let `Spec H' → Spec H` be a
homomorphism of reductive groups that restricts to `D(p) : D(X') → D(X)` on split maximal tori. If
`p : X → X'` is injective and maps roots to roots, then the homomorphism is dominant: it is
injective on coordinate rings. -/
theorem injective_of_injective_of_forall_mem_nontrivialAdjointWeights
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H'))
    (hroot : ∀ α ∈ nontrivialAdjointWeights T.coordinateMap.hom,
      p α ∈ nontrivialAdjointWeights T'.coordinateMap.hom) :
    Function.Injective φ.hom := by
  refine CommHopfAlgCat.injective_of_surjective_differential (D := k) hH.geometricallyConnected
    φ.hom ?_
  rw [show ⇑(derivationCompLieHom (B := k) φ.hom) = derivationComp φ.hom from
    funext (derivationCompLieHom_apply φ.hom)]
  refine φ.hom.cotangentSpaceMap_injective_iff_derivationComp_surjective.mp ?_
  rw [← LinearMap.dualMap_surjective_iff, ← dualCotangentMap_eq_dualMap]
  exact dualCotangentMap_surjective h hp hH hH' hroot

variable [Finite (_ ⧸ p.range)]

omit hp in
/-- The differential is injective on `Lie T'`. -/
private theorem eq_zero_of_mem_one_of_dualCotangentMap_eq_zero
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H'))
    {x : Dual k (Bialgebra.CotangentSpace k H')}
    (hx : x ∈ adjointWeightSpace T'.coordinateMap.hom 1) (hx₀ : dualCotangentMap φ.hom x = 0) :
    x = 0 := by
  obtain ⟨c, rfl⟩ := (T'.mem_adjointWeightSpace_one_iff_mem_range_tangentVector hH').mp hx
  suffices c = 0 by rw [this, map_zero]
  -- A multiple of every character is in the image of `p`.
  refine LinearMap.ext fun χ ↦ ?_
  obtain ⟨α, hα⟩ := p.range.pow_index_mem (.ofAdd χ)
  have h0 := apply_eq_zero_of_dualCotangentMap_tangentVector_eq_zero h hx₀ α
  rw [hα, toAdd_pow, toAdd_ofAdd, map_nsmul] at h0
  have : p.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact (smul_eq_zero_iff_right Subgroup.FiniteIndex.index_ne_zero).mp h0

omit hp in
/-- The differential of a homomorphism from a reductive group is injective if its restriction to
split maximal tori has finite kernel. -/
private theorem dualCotangentMap_injective
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H')) :
    Function.Injective (dualCotangentMap φ.hom) := by
  -- On a root space: the coroot vector of an `sl₂`-triple would be in the kernel.
  have hroot (α : Multiplicative (ULift.{u} (Fin r') →₀ ℤ)) :
      ∀ x ∈ adjointWeightSpace T'.coordinateMap.hom α, dualCotangentMap φ.hom x = 0 → x = 0 := by
    intro x hx hx₀
    by_cases hα : α = 1
    · exact eq_zero_of_mem_one_of_dualCotangentMap_eq_zero h hH' (hα ▸ hx) hx₀
    by_contra hne
    obtain ⟨c, hc, hc₀, hc', -⟩ := exists_mem_one_of_dualCotangentMap_eq_zero hH' hα hx hx₀ hne
    exact hc₀ (eq_zero_of_mem_one_of_dualCotangentMap_eq_zero h hH' hc hc')
  let : DecidableEq (SplitTorus.characterGroup (ULift.{u} (Fin r'))) := Classical.decEq _
  -- The differential respects the decompositions into weight spaces.
  let _ := (isInternal_adjointWeightSpace T'.coordinateMap.hom).chooseDecomposition
  let _ := (isInternal_adjointWeightSpace (T'.coordinateMap.hom.comp φ.hom)).chooseDecomposition
  have hinj := (dualCotangentMap φ.hom).injective_comp_subtype_iSup_of_injOn (S := Set.univ)
    (fun α _ hx ↦ φ.hom.dualCotangentMap_mem_adjointWeightSpace _ α hx) fun α _ ↦
      LinearMap.disjoint_ker_iff_injOn.mp (LinearMap.disjoint_ker.mpr (hroot α))
  have htop (x) : x ∈ ⨆ α : (Set.univ : Set (SplitTorus.characterGroup (ULift.{u} (Fin r')))),
      adjointWeightSpace T'.coordinateMap.hom α := by
    rw [iSup_subtype, iSup_univ, (isInternal_adjointWeightSpace _).submodule_iSup_eq_top]
    exact Submodule.mem_top
  intro x y hxy
  exact congrArg Subtype.val (@hinj ⟨x, htop x⟩ ⟨y, htop y⟩
    (by simpa only [LinearMap.comp_apply, Submodule.subtype_apply] using hxy))

omit hp in
/-- The differential of a homomorphism from a reductive group is injective on the Lie algebra if its
restriction to split maximal tori has finite kernel. -/
private theorem derivationCompLieHom_injective
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H')) :
    Function.Injective (derivationCompLieHom (B := k) φ.hom) := by
  refine .of_comp_right (g := cotangentLinearEquiv (R := k) (A := H') (B := k)) ?_
    (cotangentLinearEquiv (R := k) (A := H') (B := k)).surjective
  convert (cotangentLinearEquiv (R := k) (A := H) (B := k)).injective.comp
    (dualCotangentMap_injective h hH') using 1
  exact funext fun x ↦ by simp [derivationCompLieHom_apply, cotangentLinearEquiv_dualCotangentMap]

omit hp in
/-- **The torus contains the kernel.** Over a field of characteristic zero, let `Spec H' → Spec H`
be a homomorphism from a reductive group that restricts to `D(p) : D(X') → D(X)` on split maximal
tori. If `p : X → X'` has finite cokernel, then the torus of `Spec H'` contains the kernel. -/
theorem definingIdeal_le_kernelHopfIdeal_of_finite_quotient
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H')) :
    T'.definingIdeal ≤ CommHopfAlgCat.kernelHopfIdeal φ := by
  -- The kernel is finite because the differential is injective, and reduced by Cartier's theorem.
  have : Module.Finite k (CommHopfAlgCat.quotient H' (CommHopfAlgCat.kernelHopfIdeal φ)) :=
    CommHopfAlgCat.moduleFinite_quotient_kernelHopfIdeal_of_derivationCompLieHom_injective
      (derivationCompLieHom_injective h hH')
  have : IsReduced (CommHopfAlgCat.quotient H' (CommHopfAlgCat.kernelHopfIdeal φ)) :=
    HopfAlgebra.isReduced_of_charZero k _
  exact T'.definingIdeal_le_of_isCentral hH'
    ((CommHopfAlgCat.isNormal_kernelHopfIdeal φ).isCentral_of_finite_of_isReduced
      hH'.geometricallyConnected)

/-- **A criterion for isogenies of split reductive groups.** Over a field of characteristic zero,
let `Spec H' → Spec H` be a homomorphism of reductive groups that restricts to `D(p) : D(X') → D(X)`
on split maximal tori. If `p : X → X'` is injective with finite cokernel and maps roots to roots,
then the homomorphism is an isogeny. -/
theorem isIsogeny_of_injective_of_forall_mem_nontrivialAdjointWeights
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H'))
    (hroot : ∀ α ∈ nontrivialAdjointWeights T.coordinateMap.hom,
      p α ∈ nontrivialAdjointWeights T'.coordinateMap.hom) :
    CommHopfAlgCat.IsIsogeny φ :=
  CommHopfAlgCat.isIsogeny_of_injective_of_derivationCompLieHom_injective
    (injective_of_injective_of_forall_mem_nontrivialAdjointWeights h hp hH hH' hroot)
    (derivationCompLieHom_injective h hH')

end Field

end TauCeti.SplitMaximalTorus
