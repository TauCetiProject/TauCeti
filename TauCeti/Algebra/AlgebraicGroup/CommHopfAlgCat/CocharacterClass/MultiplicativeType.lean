/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Galois
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting

/-!
# Cocharacters of groups of multiplicative type over field extensions

Let `H` be the coordinate algebra of a group of multiplicative type over `k`, for instance a torus,
and let `K` be an extension of `k`. If the characters over an intermediate extension `E` span
`E ⊗[k] H`, then every cocharacter over `K` is already defined over `E`: it sends characters to
monomials, so its Laurent polynomials on `H` have coefficients in `E`.

Every group of multiplicative type is split by a finite extension `L`. Inside an algebraic closure
of `K`, every cocharacter over `K` is therefore defined over `K ∩ L`, which is finite over `k`. So
the stabilizer of a cocharacter in `Gal(K/k)` is open for the Krull topology, also when `K` is
transcendental over `k` as for `ℂ / ℚ`.

See J. S. Milne, *Algebraic Groups* (2017), Chapter 12.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.CocharacterClass

universe u

/-- If the characters over `E` span the coordinate algebra `E ⊗[k] H`, the values on `H` of every
cocharacter over an integral domain `K` that is an `E`-algebra have coefficients in the image of
`E`. -/
theorem coeff_hom_one_tmul_mem_range_of_span_groupLike {k E K : Type u} [CommRing k] [CommRing E]
    [CommRing K] [IsDomain K] [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K]
    {H : CommHopfAlgCat.{u} k}
    (hE : Submodule.span E (Set.range (_root_.GroupLike.val (R := E) (A := E ⊗[k] H))) = ⊤)
    (μ : baseChange (K := K) H ⟶ CommHopfAlgCat.of K (LaurentPolynomial K)) (h : H) (n : ℤ) :
    (μ.hom (1 ⊗ₜ h)).coeff n ∈ Set.range (algebraMap E K) := by
  let e := Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k E H K
  suffices hx : ∀ x : E ⊗[k] H, (μ.hom (e (1 ⊗ₜ[E] x))).coeff n ∈ Set.range (algebraMap E K) by
    simpa [e] using hx (1 ⊗ₜ h)
  intro x
  have hxE : x ∈ Submodule.span E
      (Set.range (_root_.GroupLike.val (R := E) (A := E ⊗[k] H))) := hE ▸ Submodule.mem_top
  induction hxE using Submodule.span_induction with
  | mem _ hg =>
    obtain ⟨g, rfl⟩ := hg
    have hg' := ((groupLikeBaseChange (K := K) g).isGroupLikeElem_val.map e).map μ.hom
    rw [val_groupLikeBaseChange, AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_of] at hg'
    obtain ⟨m, hm⟩ := hg'
    rw [← hm]
    by_cases hmn : m.toAdd = n
    · exact ⟨1, by simp [hmn]⟩
    · exact ⟨0, by simp [Ne.symm hmn]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by simp [TensorProduct.tmul_add, ha, hb]⟩
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨c * a, ?_⟩
    rw [TensorProduct.tmul_smul, ← algebraMap_smul K c ((1 : K) ⊗ₜ[E] x), map_smul, map_smul]
    simp only [map_mul, ha, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]

/-- Extending the scalars of a cocharacter from `K` to `Ω` maps the coefficients of its values on
`H` along `K → Ω`. -/
private theorem exists_coeff_hom_one_tmul_eq_algebraMap {k K Ω : Type u} [CommRing k] [CommRing K]
    [CommRing Ω] [Algebra k K] [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω]
    {H : CommHopfAlgCat.{u} k}
    (μ : baseChange (K := K) H ⟶ CommHopfAlgCat.of K (LaurentPolynomial K)) :
    ∃ ν : baseChange (K := Ω) H ⟶ CommHopfAlgCat.of Ω (LaurentPolynomial Ω),
      ∀ (h : H) (n : ℤ),
        (ν.hom (1 ⊗ₜ h)).coeff n = algebraMap K Ω ((μ.hom (1 ⊗ₜ h)).coeff n) := by
  refine ⟨(baseChangeTowerIso (E := K) k Ω H).inv ≫ baseChangeMap (K := Ω) μ ≫
    CommHopfAlgCat.ofHom (AddMonoidAlgebra.scalarTensorBialgEquiv K Ω (G := ℤ)).toBialgHom,
    fun h n ↦ ?_⟩
  have hν : ((baseChangeTowerIso (E := K) k Ω H).inv ≫ baseChangeMap (K := Ω) μ ≫
      CommHopfAlgCat.ofHom
        (AddMonoidAlgebra.scalarTensorBialgEquiv K Ω (G := ℤ)).toBialgHom).hom (1 ⊗ₜ h) =
      AddMonoidAlgebra.scalarTensorBialgEquiv K Ω (G := ℤ) (1 ⊗ₜ[K] μ.hom (1 ⊗ₜ h)) :=
    congrArg (AddMonoidAlgebra.scalarTensorBialgEquiv K Ω (G := ℤ))
      ((congrArg _ (baseChangeTowerIso_inv_apply k Ω H 1 h)).trans
        (baseChangeMap_apply_tmul μ 1 (1 ⊗ₜ h)))
  rw [hν]
  simp

/-- Suppose that the characters over `E` span the coordinate algebra `E ⊗[k] H`, and that `E` and
`K` both map to an integral domain `Ω`. An automorphism of `K` over `k` fixing every element of `K`
whose image in `Ω` comes from `E` fixes every cocharacter class over `K`. -/
theorem smul_eq_self_of_span_groupLike {k E K : Type u} (Ω : Type u) [CommRing k] [CommRing E]
    [CommRing K] [CommRing Ω] [IsDomain Ω] [Algebra k E] [Algebra k K] [Algebra k Ω] [Algebra E Ω]
    [Algebra K Ω] [IsScalarTower k E Ω] [IsScalarTower k K Ω] {H : CommHopfAlgCat.{u} k}
    (hE : Submodule.span E (Set.range (_root_.GroupLike.val (R := E) (A := E ⊗[k] H))) = ⊤)
    {σ : K ≃ₐ[k] K} (hσ : ∀ x : K, algebraMap K Ω x ∈ Set.range (algebraMap E Ω) → σ x = x)
    (X : CocharacterClass (baseChange (K := K) H)) : σ • X = X := by
  refine CocharacterClass.induction_on X fun μ ↦ ?_
  rw [smul_ofHom]
  refine congrArg ofHom (scalarConjCocharacter_eq_self_iff.mpr fun h n ↦ hσ _ ?_)
  obtain ⟨ν, hν⟩ := exists_coeff_hom_one_tmul_eq_algebraMap (Ω := Ω) μ
  rw [← hν]
  exact coeff_hom_one_tmul_mem_range_of_span_groupLike hE ν h n

section FiniteType

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- If the characters over `k` of a group span its coordinate algebra, for instance for a split
torus, every automorphism over `k` of an integral domain `K` fixes every cocharacter class of the
group over `K`. -/
theorem smul_eq_self_of_groupLikeSpanned {K : Type u} [CommRing K] [IsDomain K] [Algebra k K]
    (hH : DiagonalizableGroup.groupLikeSpannedProperty k H)
    (σ : K ≃ₐ[k] K) (X : CocharacterClass (baseChange (K := K) H.obj)) : σ • X = X := by
  -- Read the splitting hypothesis over `k ⊗[k] H`, where the coefficient criterion applies.
  have hk : Submodule.span k
      (Set.range (_root_.GroupLike.val (R := k) (A := k ⊗[k] H.obj))) = ⊤ := by
    rw [← Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top]
    exact (Subcoalgebra.groupLikeSetSpan_eq_top_iff_of_coalgEquiv
      (Bialgebra.TensorProduct.lid k H.obj).toCoalgEquiv).mpr
        ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp hH)
  exact smul_eq_self_of_span_groupLike K hk (by rintro _ ⟨a, rfl⟩; exact σ.commutes a) X

variable {K : Type u} [Field K] [Algebra k K]

/-- For a group of multiplicative type over `k` and an extension `K` of `k`, the automorphisms of
`K` fixing some finite extension of `k` preserve every cocharacter class over `K`. -/
theorem exists_finiteDimensional_fixingSubgroup_le_stabilizer
    (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      ∀ X : CocharacterClass (baseChange (K := K) H.obj),
        E.fixingSubgroup ≤ MulAction.stabilizer Gal(K/k) X := by
  obtain ⟨L, hL⟩ := hH.exists_finiteGalois_groupLikeSpanned_baseChange
  -- Embed a finite splitting field `L` in an algebraic closure `Ω` of `K`, and take `E = K ∩ L`.
  let Ω := AlgebraicClosure K
  let i : L →ₐ[k] Ω := IsAlgClosed.lift
  let _ : Algebra L Ω := i.toRingHom.toAlgebra
  have : IsScalarTower k L Ω := IsScalarTower.of_algHom i
  have hspan := Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp hL)
  let j : K →ₐ[k] Ω := IsScalarTower.toAlgHom k K Ω
  have : FiniteDimensional k i.fieldRange :=
    (AlgEquiv.ofInjectiveField i).toLinearEquiv.finiteDimensional
  let f : i.fieldRange.comap j →ₐ[k] i.fieldRange :=
    (j.comp (i.fieldRange.comap j).val).codRestrict i.fieldRange.toSubalgebra fun x ↦ x.property
  refine ⟨i.fieldRange.comap j, FiniteDimensional.of_injective f.toLinearMap f.injective,
    fun X σ hσ ↦ MulAction.mem_stabilizer_iff.mpr ?_⟩
  exact smul_eq_self_of_span_groupLike Ω hspan
    (fun x hx ↦ (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x hx) X

/-- Over any extension, possibly transcendental, the stabilizer of a cocharacter class of a group of
multiplicative type is open for the Krull topology. -/
theorem isOpen_stabilizer_of_multiplicativeType
    (hH : multiplicativeTypeCommHopfAlgProperty k H)
    (X : CocharacterClass (baseChange (K := K) H.obj)) :
    IsOpen (MulAction.stabilizer Gal(K/k) X : Set Gal(K/k)) := by
  obtain ⟨E, _, hE⟩ := exists_finiteDimensional_fixingSubgroup_le_stabilizer (K := K) hH
  exact Subgroup.isOpen_mono (hE X) E.fixingSubgroup_isOpen

end FiniteType

end TauCeti.CocharacterClass
