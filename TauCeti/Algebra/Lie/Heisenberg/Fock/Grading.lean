/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.Data.Finsupp.Weight.NatSucc
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous.Derivation
import TauCeti.RingTheory.Derivation.Basic

/-!
# Creation-weight pieces of the Heisenberg Fock space

For a basis b of the Heisenberg module H, the creation generator at index n
has weight n + 1. These weights differ from ordinary symmetric-algebra degree.
Polynomial coordinates give an internal graded algebra on the existing Fock carrier.
Every piece is finitely generated as an R-module when the basis index type is finite.
The grading is independent of the basis and requires no bilinear form or nondegeneracy;
linear maps of the current module preserve its pieces. Weight one is exactly the range
of the current creation map at index zero.

The basis-free Euler derivation `degreeDerivation` scales the creation generator at index j
by j + 1. Its polynomial-coordinate comparison is `equivMvPolynomial_degreeDerivation`;
`degreeDerivation_apply_of_mem_weightPiece` gives multiplication by d on weight piece d,
and `degreeDerivation_creation_commutator` gives the commutator (j + 1) times creation
at index j, corresponding to the negative mode h(-(j + 1)).

Signed pieces extend the grading to integer weights, with negative pieces zero. For any
bilinear form B, the annihilation operator at index j lowers signed weight by j + 1.
The image formula and restricted linear equivalence transport each piece to weighted
homogeneous polynomials. For H = R, the singleton basis recovers the natural-index
coordinates and the ranks 1, 1, 2, 3, 5 in weights zero through four.

The creation and annihilation degree laws, signed grading, exponent fibres and dimension
calculation adapt Fedor K. Popov's VOA/Examples/HeisenbergNFock.lean,
VOA/Examples/HeisenbergGrading.lean and VOA/Examples/HeisenbergStructure.lean at revision
faedf8eb9e3fe275d3ac09e645aac694e496e965 of
[Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA). Leonardo Rastelli is credited for
informal mathematical contributions in the source project.
-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {R H ι : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The creation-weight piece determined by a basis of the Heisenberg module. -/
def weightPiece (b : Module.Basis ι R H) (w : ℕ) :
    Submodule R (TauCeti.HeisenbergFockSpace R H) :=
  Submodule.comap
    (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).toLinearMap
    (MvPolynomial.weightedHomogeneousSubmodule R (fun p : Σ _ : ℕ, ι => p.1 + 1) w)

/-- Membership is weighted homogeneity in the creation-basis polynomial coordinates. -/
@[simp]
theorem mem_weightPiece (b : Module.Basis ι R H) {w : ℕ}
    {p : TauCeti.HeisenbergFockSpace R H} :
    p ∈ weightPiece b w ↔
      (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b) p).IsWeightedHomogeneous
        (fun q : Σ _ : ℕ, ι => q.1 + 1) w := by
  rw [weightPiece, Submodule.mem_comap, MvPolynomial.mem_weightedHomogeneousSubmodule]
  simp only [AlgEquiv.toLinearMap_apply]

/-- A creation-weight piece is the image of the corresponding weighted polynomial piece
under the inverse coordinate equivalence. -/
theorem weightPiece_eq_map (b : Module.Basis ι R H) :
    weightPiece b = fun w =>
      (MvPolynomial.weightedHomogeneousSubmodule R (fun p : Σ _ : ℕ, ι => p.1 + 1) w).map
        (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).symm.toLinearMap := by
  funext w
  rw [weightPiece, Submodule.comap_equiv_eq_map_symm]
  -- The inverse linear map is definitionally the underlying map of the inverse algebra equivalence.
  rfl

/-- Polynomial coordinates restrict to a linear equivalence on every creation-weight piece. -/
def weightPieceEquiv (b : Module.Basis ι R H) (w : ℕ) :
    weightPiece b w ≃ₗ[R]
      MvPolynomial.weightedHomogeneousSubmodule R (fun p : Σ _ : ℕ, ι => p.1 + 1) w :=
  (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).toLinearEquiv.ofSubmodule'
    (MvPolynomial.weightedHomogeneousSubmodule R (fun p : Σ _ : ℕ, ι => p.1 + 1) w)

/-- The restricted coordinate equivalence agrees with polynomial coordinates on Fock states. -/
@[simp]
theorem coe_weightPieceEquiv_apply (b : Module.Basis ι R H) (w : ℕ)
    (x : weightPiece b w) :
    (weightPieceEquiv b w x : MvPolynomial (Σ _ : ℕ, ι) R) =
      SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b) x := by
  unfold weightPieceEquiv
  -- The algebra and linear coordinate equivalences have the same underlying map.
  exact LinearEquiv.ofSubmodule'_apply _ _ _

/-- The inverse restricted coordinate equivalence agrees with the inverse polynomial map. -/
@[simp]
theorem coe_weightPieceEquiv_symm_apply (b : Module.Basis ι R H) (w : ℕ)
    (x : MvPolynomial.weightedHomogeneousSubmodule R (fun p : Σ _ : ℕ, ι => p.1 + 1) w) :
    ((weightPieceEquiv b w).symm x : TauCeti.HeisenbergFockSpace R H) =
      (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).symm x := by
  unfold weightPieceEquiv
  -- The inverse algebra and linear coordinate equivalences have the same underlying map.
  exact LinearEquiv.ofSubmodule'_symm_apply _ _ _

/-- Creation-weight pieces form an internal direct sum, for any basis index type. -/
theorem isInternal_weightPiece (b : Module.Basis ι R H) :
    DirectSum.IsInternal (weightPiece b) := by
  rw [weightPiece_eq_map]
  exact MvPolynomial.WeightedHomogeneousSubmodule.isInternal_map
    (fun p : Σ _ : ℕ, ι => p.1 + 1)
    (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).symm

/-- Every Fock state has a unique finite decomposition into creation-weight pieces. -/
instance (b : Module.Basis ι R H) : DirectSum.Decomposition (weightPiece b) :=
  (isInternal_weightPiece b).chooseDecomposition

/-- Multiplication of Fock states adds their creation weights. -/
instance (b : Module.Basis ι R H) : SetLike.GradedMonoid (weightPiece b) := by
  rw [weightPiece_eq_map]
  exact MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid_map
    (fun p : Σ _ : ℕ, ι => p.1 + 1)
    (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).symm

/-- The generator of the basis vector at creation index n has weight n + 1. -/
private theorem ι_single_basis_mem_weightPiece (b : Module.Basis ι R H) (n : ℕ) (i : ι) :
    SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single n (b i)) ∈ weightPiece b (n + 1) := by
  rw [mem_weightPiece]
  rw [equivMvPolynomial_ι_single_basis]
  exact MvPolynomial.isWeightedHomogeneous_X (R := R) (fun p : Σ _ : ℕ, ι => p.1 + 1) ⟨n, i⟩

/-- With finitely many basis vectors, each creation-weight piece is finitely generated. -/
instance [Finite ι] (b : Module.Basis ι R H) (w : ℕ) :
    Module.Finite R (weightPiece b w) := by
  classical
  have hs : {p : Σ _ : ℕ, ι | p.1 + 1 ≤ w}.Finite :=
    (Set.finite_range fun q : Fin w × ι => (⟨q.1.val, q.2⟩ : Σ _ : ℕ, ι)).subset
      fun p hp => ⟨(⟨p.1, Nat.lt_of_succ_le hp⟩, p.2), by cases p; rfl⟩
  have : Module.Finite R
      (MvPolynomial.weightedHomogeneousSubmodule R (fun p : Σ _ : ℕ, ι => p.1 + 1) w) :=
    Module.Finite.of_fg (MvPolynomial.weightedHomogeneousSubmodule_fg_of_finite_le
      (fun p : Σ _ : ℕ, ι => p.1 + 1) (fun p => Nat.succ_ne_zero p.1) w hs)
  exact Module.Finite.of_surjective (weightPieceEquiv b w).symm.toLinearMap
    (weightPieceEquiv b w).symm.surjective

/-- The rank of a creation-weight piece counts finite exponent vectors of that weight. -/
theorem finrank_weightPiece [Nontrivial R] (b : Module.Basis ι R H) (w : ℕ) :
    Module.finrank R (weightPiece b w) =
      Nat.card ↥{d : (Σ _ : ℕ, ι) →₀ ℕ | Finsupp.weight (fun p => p.1 + 1) d = w} := by
  rw [(weightPieceEquiv b w).finrank_eq,
    MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport R
    {d : (Σ _ : ℕ, ι) →₀ ℕ | Finsupp.weight (fun p => p.1 + 1) d = w})

/-- The weight-zero Fock piece has finrank one for any basis index type. -/
@[simp]
theorem finrank_weightPiece_zero (b : Module.Basis ι R H) :
    Module.finrank R (weightPiece b 0) = 1 := by
  rcases subsingleton_or_nontrivial R with h | h
  · let _ := h
    exact Module.finrank_subsingleton
  · let _ := h
    classical
    let _ := Finsupp.nonTorsionWeight_of ℕ (fun p : Σ _ : ℕ, ι => p.1 + 1)
      (fun p => Nat.succ_ne_zero p.1)
    rw [finrank_weightPiece]
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun d e => Subtype.ext ?_⟩, ⟨⟨0, by simp⟩⟩⟩
    exact (Finsupp.weight_eq_zero_iff_eq_zero _).mp d.property |>.trans
      ((Finsupp.weight_eq_zero_iff_eq_zero _).mp e.property).symm
/-- A positive piece for an infinite basis has finrank zero over a nontrivial ring. -/
theorem finrank_weightPiece_of_infinite [Nontrivial R] [Infinite ι]
    (b : Module.Basis ι R H) (w : ℕ) (hw : w ≠ 0) :
    Module.finrank R (weightPiece b w) = 0 := by
  classical
  let f (i : ι) : {d : (Σ _ : ℕ, ι) →₀ ℕ // Finsupp.weight (fun p => p.1 + 1) d = w} :=
    ⟨Finsupp.single ⟨0, i⟩ w, by simp [Finsupp.weight_single]⟩
  have : Infinite {d : (Σ _ : ℕ, ι) →₀ ℕ // Finsupp.weight (fun p => p.1 + 1) d = w} := by
    apply Infinite.of_injective f
    intro i j h
    exact congrArg (fun p : Σ _ : ℕ, ι => p.2)
      (Finsupp.single_left_injective hw (congrArg Subtype.val h))
  rw [finrank_weightPiece]
  exact Nat.card_eq_zero_of_infinite

private theorem singleton_coordinates (p : TauCeti.HeisenbergFockSpace R R) :
    SymmetricAlgebra.equivMvPolynomial
      (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)) p =
    MvPolynomial.rename (Equiv.sigmaUnique ℕ fun _ => PUnit.{1})
      (SymmetricAlgebra.equivMvPolynomial
        (Finsupp.basis fun _ : ℕ => Module.Basis.singleton PUnit.{1} R) p) := by
  have h := SymmetricAlgebra.equivMvPolynomial_map
    (Finsupp.basis fun _ : ℕ => Module.Basis.singleton PUnit.{1} R)
    (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R))
    (LinearMap.id : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R))
    (Equiv.sigmaUnique ℕ fun _ => PUnit.{1})
    (fun i => by simp [Finsupp.coe_basis, Finsupp.coe_basisSingleOne]) p
  simpa using h

/-- For the singleton basis, membership uses the original natural-index polynomial coordinates. -/
theorem mem_weightPiece_singleton {w : ℕ} {p : TauCeti.HeisenbergFockSpace R R} :
    p ∈ weightPiece (Module.Basis.singleton PUnit.{1} R) w ↔
      (SymmetricAlgebra.equivMvPolynomial
        (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)) p).IsWeightedHomogeneous
          Nat.succ w := by
  rw [mem_weightPiece, singleton_coordinates,
    MvPolynomial.isWeightedHomogeneous_rename_equiv_iff]
  simp only [Equiv.coe_sigmaUnique, Function.comp_def, Nat.succ_eq_add_one]

/-- The rank-one specialization counts natural-index exponent vectors of the creation weight. -/
theorem finrank_weightPiece_singleton [Nontrivial R] (w : ℕ) :
    Module.finrank R (weightPiece (Module.Basis.singleton PUnit.{1} R) w) =
      Nat.card ↥{d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w} := by
  rw [finrank_weightPiece]
  exact Nat.card_congr (Equiv.finsuppWeightEquiv
    (Equiv.sigmaUnique ℕ fun _ => PUnit.{1}) Nat.succ w)

/-- The singleton-basis Fock weight-1 piece has rank 1. -/
theorem finrank_weightPiece_singleton_one [Nontrivial R] :
    Module.finrank R (weightPiece (Module.Basis.singleton PUnit.{1} R) 1) = 1 := by
  rw [finrank_weightPiece_singleton, Nat.card_congr (TauCeti.natSuccWeightEquiv 1),
    Nat.card_eq_fintype_card]
  decide

/-- The singleton-basis Fock weight-2 piece has rank 2. -/
theorem finrank_weightPiece_singleton_two [Nontrivial R] :
    Module.finrank R (weightPiece (Module.Basis.singleton PUnit.{1} R) 2) = 2 := by
  rw [finrank_weightPiece_singleton, Nat.card_congr (TauCeti.natSuccWeightEquiv 2),
    Nat.card_eq_fintype_card]
  decide

/-- The singleton-basis Fock weight-3 piece has rank 3. -/
theorem finrank_weightPiece_singleton_three [Nontrivial R] :
    Module.finrank R (weightPiece (Module.Basis.singleton PUnit.{1} R) 3) = 3 := by
  rw [finrank_weightPiece_singleton, Nat.card_congr (TauCeti.natSuccWeightEquiv 3),
    Nat.card_eq_fintype_card]
  decide

/-- The singleton-basis Fock weight-4 piece has rank 5. -/
theorem finrank_weightPiece_singleton_four [Nontrivial R] :
    Module.finrank R (weightPiece (Module.Basis.singleton PUnit.{1} R) 4) = 5 := by
  rw [finrank_weightPiece_singleton, Nat.card_congr (TauCeti.natSuccWeightEquiv 4),
    Nat.card_eq_fintype_card]
  decide

/-- Creation weight zero consists exactly of scalar multiples of the vacuum, for any basis. -/
theorem weightPiece_zero_eq_span (b : Module.Basis ι R H) :
    weightPiece b 0 = R ∙ (1 : TauCeti.HeisenbergFockSpace R H) := by
  let E := SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ ↦ b)
  ext p
  constructor
  · intro hp
    have hp' := (mem_weightPiece b).mp hp
    have hE : E p = MvPolynomial.C ((E p).coeff 0) :=
      hp'.eq_C_coeff_zero (fun i ↦ Nat.succ_pos i.1)
    have hstate : p = algebraMap R (TauCeti.HeisenbergFockSpace R H) ((E p).coeff 0) := by
      apply E.injective
      exact hE.trans (E.commutes ((E p).coeff 0)).symm
    rw [hstate, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro hp
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      (SetLike.one_mem_graded (weightPiece b)) hp

/-- A creation generator associated to any state of H has its creation weight. -/
theorem ι_single_mem_weightPiece
    (b : Module.Basis ι R H) (j : ℕ) (h : H) :
    SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single j h) ∈ weightPiece b (j + 1) := by
  have hr : LinearMap.range (SymmetricAlgebra.ι R (ℕ →₀ H) ∘ₗ Finsupp.lsingle j) ≤
      weightPiece b (j + 1) := by
    rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, ⟨i, rfl⟩, rfl⟩
    simpa only [SetLike.mem_coe, LinearMap.comp_apply, Finsupp.lsingle_apply] using
      ι_single_basis_mem_weightPiece b j i
  exact hr ⟨h, rfl⟩

/-- The full weight-one space consists exactly of the states h(-1)|0⟩, for arbitrary h. -/
theorem weightPiece_one_eq_range (b : Module.Basis ι R H) :
    weightPiece b 1 = LinearMap.range (SymmetricAlgebra.ι R (ℕ →₀ H) ∘ₗ Finsupp.lsingle 0) := by
  classical
  let E := SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ ↦ b)
  let f : H →ₗ[R] HeisenbergFockSpace R H :=
    SymmetricAlgebra.ι R (ℕ →₀ H) ∘ₗ Finsupp.lsingle 0
  apply le_antisymm
  · intro p hp
    have hp' := (mem_weightPiece b).mp hp
    have hm : E.symm (E p) ∈ LinearMap.range f := by
      generalize E p = x at hp' ⊢
      induction hp' using MvPolynomial.IsWeightedHomogeneous.induction_on with
      | zero => simp
      | add x y _ _ hx hy =>
        simpa only [map_add] using Submodule.add_mem (LinearMap.range f) hx hy
      | monomial d c hd =>
        obtain ⟨i, hwi, hi⟩ :=
          (Finsupp.weight_eq_one_iff_of_pos (fun i : Σ _ : ℕ, ι ↦ i.1 + 1)
            (fun i ↦ Nat.succ_pos i.1)).mp hd
        have h0 : i.1 = 0 := by omega
        rcases i with ⟨n, i⟩
        dsimp at h0
        subst n
        rw [hi, ← MvPolynomial.C_mul_X_pow_eq_monomial, pow_one, map_mul,
          SymmetricAlgebra.equivMvPolynomial_symm_X, Finsupp.coe_basis]
        refine ⟨c • b i, ?_⟩
        have hC : E.symm (MvPolynomial.C c) = algebraMap R (HeisenbergFockSpace R H) c :=
          E.symm.commutes c
        rw [hC, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact map_smul f c (b i)
    simpa only [E.symm_apply_apply] using hm
  · rintro _ ⟨h, rfl⟩
    exact ι_single_mem_weightPiece b 0 h

end TauCeti.HeisenbergFockSpace

namespace Module.Basis
open TauCeti TauCeti.HeisenbergFockSpace
variable {R H ι : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- Creation at index zero identifies the full weight-one piece with the generator module. -/
def weightPieceOneEquiv (b : Module.Basis ι R H) : weightPiece b 1 ≃ₗ[R] H :=
  ((LinearEquiv.ofInjective
      (SymmetricAlgebra.ι R (ℕ →₀ H) ∘ₗ Finsupp.lsingle 0)
      ((SymmetricAlgebra.ι_injective R (ℕ →₀ H)).comp (Finsupp.single_injective 0))).trans
    (LinearEquiv.ofEq _ _ (weightPiece_one_eq_range b).symm)).symm

/-- The inverse equivalence is the actual creation state h(-1)|0⟩. -/
@[simp]
theorem coe_weightPieceOneEquiv_symm_apply (b : Module.Basis ι R H) (h : H) :
    ((b.weightPieceOneEquiv).symm h : HeisenbergFockSpace R H) =
      SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single 0 h) := by
  simp only [weightPieceOneEquiv, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply, LinearMap.comp_apply,
    Finsupp.lsingle_apply]

/-- The forward equivalence recovers the generator of an actual creation state. -/
@[simp]
theorem weightPieceOneEquiv_apply_ι_single (b : Module.Basis ι R H) (h : H) :
    b.weightPieceOneEquiv
      ⟨SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single 0 h), ι_single_mem_weightPiece b 0 h⟩ = h := by
  apply (LinearEquiv.eq_symm_apply b.weightPieceOneEquiv).mp
  apply Subtype.ext
  exact (b.coe_weightPieceOneEquiv_symm_apply h).symm

/-- An infinite generator basis prevents finite generation of the weight-one piece. -/
theorem not_moduleFinite_weightPiece_one [Nontrivial R] [Infinite ι]
    (b : Module.Basis ι R H) : ¬Module.Finite R (weightPiece b 1) := by
  exact Module.not_finite_of_infinite_basis (b.map b.weightPieceOneEquiv.symm)

end Module.Basis

namespace TauCeti.HeisenbergFockSpace
variable {R H ι : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- A linear map on the current module preserves creation-weight pieces of Fock space. -/
theorem map_mem_weightPiece {H' κ : Type*}
    [AddCommGroup H'] [Module R H'] (b : Module.Basis ι R H) (b' : Module.Basis κ R H')
    (f : H →ₗ[R] H') {w : ℕ} {p : HeisenbergFockSpace R H} (hp : p ∈ weightPiece b w) :
    SymmetricAlgebra.map R (Finsupp.mapRange.linearMap f) p ∈ weightPiece b' w := by
  let E := SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ ↦ b)
  let Φ := (SymmetricAlgebra.map R (Finsupp.mapRange.linearMap f)).comp E.symm.toAlgHom
  have hvars (i : Σ _ : ℕ, ι) : Φ (MvPolynomial.X i) ∈ weightPiece b' (i.1 + 1) := by
    simpa only [Φ, E, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      SymmetricAlgebra.equivMvPolynomial_symm_X, Finsupp.coe_basis,
      SymmetricAlgebra.map_apply_ι,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single] using
      ι_single_mem_weightPiece b' i.1 (f (b i.2))
  have h := ((mem_weightPiece b).mp hp).aeval_mem (𝒜 := weightPiece b') hvars
  have he : Φ (E p) = MvPolynomial.aeval (fun i ↦ Φ (MvPolynomial.X i)) (E p) :=
    DFunLike.congr_fun (MvPolynomial.aeval_unique Φ) (E p)
  rw [← he] at h
  simpa only [Φ, E, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply] using h

/-- Creation-weight grading is independent of the chosen basis of the current module. -/
theorem weightPiece_eq_weightPiece {κ : Type*}
    (b : Module.Basis ι R H) (b' : Module.Basis κ R H) (w : ℕ) :
    weightPiece b w = weightPiece b' w := by
  apply le_antisymm
  · intro p hp
    simpa using map_mem_weightPiece b b' (LinearMap.id : H →ₗ[R] H) hp
  · intro p hp
    simpa using map_mem_weightPiece b' b (LinearMap.id : H →ₗ[R] H) hp

/-- The signed creation-weight piece on the canonical Fock space. -/
def signedWeightPiece (b : Module.Basis ι R H) (q : ℤ) :
    Submodule R (HeisenbergFockSpace R H) :=
  (MvPolynomial.weightedHomogeneousSubmodule R (fun i : Σ _ : ℕ, ι ↦ (i.1 : ℤ) + 1) q).comap
    (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ ↦ b)).toLinearMap

/-- Signed Fock weight is weighted homogeneity in polynomial coordinates. -/
theorem mem_signedWeightPiece
    (b : Module.Basis ι R H) {p : HeisenbergFockSpace R H} {q : ℤ} :
    p ∈ (signedWeightPiece b) q ↔
      (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ ↦ b) p).IsWeightedHomogeneous
        (fun i : Σ _ : ℕ, ι ↦ (i.1 : ℤ) + 1) q := by
  rw [signedWeightPiece, Submodule.mem_comap,
    MvPolynomial.mem_weightedHomogeneousSubmodule]
  simp only [AlgEquiv.toLinearMap_apply]

/-- Nonnegative signed pieces coincide with the natural creation-weight pieces. -/
@[simp]
theorem signedWeightPiece_natCast
    (b : Module.Basis ι R H) (q : ℕ) : (signedWeightPiece b) q = weightPiece b q := by
  have hw (d : (Σ _ : ℕ, ι) →₀ ℕ) :
      Finsupp.weight (fun i : Σ _ : ℕ, ι ↦ (i.1 : ℤ) + 1) d =
        (Finsupp.weight (fun i : Σ _ : ℕ, ι ↦ i.1 + 1) d : ℤ) := by
    simpa [Function.comp_def] using
      Finsupp.weight_comp (Nat.castAddMonoidHom ℤ) (fun i : Σ _ : ℕ, ι ↦ i.1 + 1) d
  ext p
  rw [mem_signedWeightPiece, mem_weightPiece]
  constructor
  · intro hp d hd
    have h := hp hd
    rw [hw] at h
    exact_mod_cast h
  · intro hp d hd
    rw [hw, hp hd]

/-- Negative signed creation-weight pieces vanish. -/
@[simp]
theorem signedWeightPiece_eq_bot_of_neg
    (b : Module.Basis ι R H) {q : ℤ} (hq : q < 0) : (signedWeightPiece b) q = ⊥ := by
  rw [signedWeightPiece,
    MvPolynomial.weightedHomogeneousSubmodule_eq_bot_of_neg
    (fun i ↦ by omega) hq, Submodule.comap_bot]
  exact LinearMap.ker_eq_bot_of_injective
    (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ ↦ b)).injective

/-- Signed creation-weight grading is independent of the chosen basis of the current module. -/
theorem signedWeightPiece_eq_signedWeightPiece {κ : Type*}
    (b : Module.Basis ι R H) (b' : Module.Basis κ R H) (d : ℤ) :
    signedWeightPiece b d = signedWeightPiece b' d := by
  by_cases hd : d < 0
  · rw [signedWeightPiece_eq_bot_of_neg b hd, signedWeightPiece_eq_bot_of_neg b' hd]
  · lift d to ℕ using le_of_not_gt hd
    rw [signedWeightPiece_natCast, signedWeightPiece_natCast]
    exact weightPiece_eq_weightPiece b b' d

/-- The annihilation mode at index j lowers signed creation weight by j + 1. -/
theorem annihilation_mem_signedWeightPiece
    (b : Module.Basis ι R H) (B : LinearMap.BilinForm R H)
    (j : ℕ) (h : H) {p : HeisenbergFockSpace R H} {q : ℤ}
    (hp : p ∈ (signedWeightPiece b) q) :
    annihilation B j h p ∈ (signedWeightPiece b) (q - j - 1) := by
  let E := SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ ↦ b)
  let D := (annihilation B j h).conjAlgEquiv E
  have hD (i : Σ _ : ℕ, ι) :
      (D (MvPolynomial.X i)).IsWeightedHomogeneous
        (fun i : Σ _ : ℕ, ι ↦ (i.1 : ℤ) + 1) ((i.1 : ℤ) + 1 + (-(j : ℤ) - 1)) := by
    have he : D (MvPolynomial.X i) =
        MvPolynomial.C (((j : R) + 1) * B h ((Finsupp.single i.1 (b i.2)) j)) := by
      rw [Derivation.conjAlgEquiv_apply,
        SymmetricAlgebra.equivMvPolynomial_symm_X, Finsupp.coe_basis]
      rw [annihilation_ι, E.commutes, Algebra.algebraMap_eq_smul_one,
        MvPolynomial.smul_eq_C_mul, mul_one]
    rw [he]
    by_cases hij : i.1 = j
    · subst j
      convert MvPolynomial.isWeightedHomogeneous_C
        (w := fun i : Σ _ : ℕ, ι ↦ (i.1 : ℤ) + 1) _ using 1
      ring
    · simp only [Finsupp.single_apply, ite_eq_right (Ne.symm hij), map_zero, mul_zero]
      exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  have hc := (mem_signedWeightPiece b).mp hp
  have hd := hc.derivation (-(j : ℤ) - 1) D hD
  apply (mem_signedWeightPiece b).mpr
  simpa only [D, Derivation.conjAlgEquiv_apply, E, AlgEquiv.symm_apply_apply,
    sub_eq_add_neg, add_assoc] using hd


/-- Every integer Heisenberg mode lowers signed creation weight by its mode index.
The form and the chosen basis need not be nondegenerate or finite. -/
theorem _root_.Module.Basis.modeOperator_mem_signedWeightPiece (b : Module.Basis ι R H)
    (B : LinearMap.BilinForm R H) (n : ℤ) (h : H) {p : HeisenbergFockSpace R H} {q : ℤ}
    (hp : p ∈ signedWeightPiece b q) :
    modeOperator B n h p ∈ signedWeightPiece b (q - n) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => simp [modeOperator_zero]
    | succ j =>
      rw [modeOperator_ofNat_succ]
      have hw : q - Int.ofNat (j + 1) = q - j - 1 := by
        simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]
        ring
      rw [hw]
      exact annihilation_mem_signedWeightPiece b B j h hp
  | negSucc j =>
    rw [modeOperator_negSucc, LinearMap.mulLeft_apply]
    apply (mem_signedWeightPiece b).mpr
    rw [map_mul]
    have hh := ι_single_mem_weightPiece b j h
    have hhZ := (mem_signedWeightPiece b).mp
      ((signedWeightPiece_natCast b (j + 1)).symm ▸ hh)
    convert hhZ.mul ((mem_signedWeightPiece b).mp hp) using 1
    push_cast
    omega

/-- Every signed creation-weight piece is finitely generated, including negative zero pieces. -/
instance moduleFinite_signedWeightPiece [Finite ι] (basis : Module.Basis ι R H) (d : ℤ) :
    Module.Finite R (signedWeightPiece basis d) := by
  by_cases hd : d < 0
  · rw [signedWeightPiece_eq_bot_of_neg basis hd]
    infer_instance
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n := ⟨d.toNat, by omega⟩
    rw [signedWeightPiece_natCast]
    infer_instance

end TauCeti.HeisenbergFockSpace

namespace TauCeti.HeisenbergFockSpace
open _root_.SymmetricAlgebra _root_.TauCeti.SymmetricAlgebra Module
variable {R H I : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The oscillator degree operator before extending by the Leibniz rule. -/
private def creationDegree : Module.End R (ℕ →₀ H) :=
  Finsupp.lsum R fun j ↦ ((j : R) + 1) • Finsupp.lsingle j

/-- The native Fock Euler derivation for creation weight, independent of a basis or a form. -/
def degreeDerivation : Derivation R (HeisenbergFockSpace R H) (HeisenbergFockSpace R H) :=
  derivationOfEnd R (ℕ →₀ H) creationDegree

/-- Euler scales a single creation generator by its creation weight. -/
@[simp]
theorem degreeDerivation_ι_single (j : ℕ) (h : H) :
    degreeDerivation (ι R (ℕ →₀ H) (Finsupp.single j h)) =
      ((j : R) + 1) • ι R (ℕ →₀ H) (Finsupp.single j h) := by
  rw [degreeDerivation, derivationOfEnd_ι, creationDegree, Finsupp.lsum_single,
    LinearMap.smul_apply, Finsupp.lsingle_apply, map_smul]

/-- Polynomial coordinates identify the native degree derivation on every Fock state. -/
theorem equivMvPolynomial_degreeDerivation (b : Module.Basis I R H)
    (p : HeisenbergFockSpace R H) :
    SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ ↦ b) (degreeDerivation p) =
      (MvPolynomial.mkDerivation R fun i : Σ _ : ℕ, I ↦ (i.1 + 1) • MvPolynomial.X i)
        (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ ↦ b) p) := by
  let e := SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ ↦ b)
  have he : degreeDerivation.conjAlgEquiv e =
      MvPolynomial.mkDerivation R (fun i : Σ _ : ℕ, I ↦ (i.1 + 1) • MvPolynomial.X i) := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.conjAlgEquiv_apply, SymmetricAlgebra.equivMvPolynomial_symm_X,
      Finsupp.coe_basis, degreeDerivation_ι_single, map_smul, MvPolynomial.mkDerivation_X]
    simp only [e, equivMvPolynomial_ι_single_basis,
      ← Nat.cast_smul_eq_nsmul R, Nat.cast_add, Nat.cast_one]
  have h := congrArg (fun D : Derivation R (MvPolynomial (Σ _ : ℕ, I) R)
      (MvPolynomial (Σ _ : ℕ, I) R) => D (e p)) he
  simpa only [Derivation.conjAlgEquiv_apply, AlgEquiv.symm_apply_apply] using h

/-- The native Euler operator acts by the actual weight on every existing Fock weight piece. -/
theorem degreeDerivation_apply_of_mem_weightPiece (b : Module.Basis I R H) {d : ℕ}
    {p : HeisenbergFockSpace R H} (hp : p ∈ weightPiece b d) : degreeDerivation p = d • p := by
  apply (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ ↦ b)).injective
  rw [equivMvPolynomial_degreeDerivation, map_nsmul]
  exact MvPolynomial.IsWeightedHomogeneous.derivation_eq_nsmul
    ((MvPolynomial.mkDerivation R fun i : Σ _ : ℕ, I ↦ (i.1 + 1) • MvPolynomial.X i))
    (fun i => MvPolynomial.mkDerivation_X R _ i) ((mem_weightPiece b).mp hp)

/-- The negative oscillator commutator fixes Euler's action on all creation generators. -/
theorem degreeDerivation_creation_commutator (B : LinearMap.BilinForm R H) (j : ℕ) (h : H) :
    (degreeDerivation (R := R) (H := H) : Module.End R (HeisenbergFockSpace R H)) *
        modeOperator B (Int.negSucc j) h -
      modeOperator B (Int.negSucc j) h *
        (degreeDerivation (R := R) (H := H) : Module.End R (HeisenbergFockSpace R H)) =
        (j + 1) • modeOperator B (Int.negSucc j) h := by
  apply LinearMap.ext
  intro p
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, modeOperator_negSucc,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz,
    degreeDerivation_ι_single, LinearMap.smul_apply]
  simp [← Nat.cast_smul_eq_nsmul R, mul_comm]

end TauCeti.HeisenbergFockSpace
