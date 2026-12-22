/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.LatticeClass.Standard
public import TauCeti.GroupTheory.GTree.Amalgam
public import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
public import TauCeti.NumberTheory.Padics.PadicInt.LocalizationAway
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.RingTheory.Localization.Ideal

/-!
# The principal congruence subgroup of `SL₂(ℤ[1/p])` as an amalgam

For a commutative ring `R` let `Γ_N(R)` be the kernel of `SL₂(R) → SL₂(R/N)`
(`TauCeti.GammaOver`), so that `Γ_N(ℤ) = Γ(N)`. Let `p` be a prime not dividing `N`, let
`R = ℤ[1/p]`, and let `A = diag(p, 1)`. Both `Γ(N)` and `A⁻¹ Γ(N) A` are subgroups of `Γ_N(R)`,
their intersection is `Γ(N) ∩ Γ₀(p)`, and `Γ_N(R)` is the amalgam

`Γ_N(ℤ[1/p]) = Γ(N) ∗_{Γ(N) ∩ Γ₀(p)} A⁻¹ Γ(N) A`

(`TauCeti.gammaAwayAmalgamEquiv`). At `N = 1` this is Ihara's decomposition of `SL₂(ℤ[1/p])`.

Both factors are written as `Γ(N)`, the second through the isomorphism `g ↦ A⁻¹ g A`. The two
embeddings of `Γ(N) ∩ Γ₀(p)` in `Γ(N)` are then the inclusion and
`g ↦ A g A⁻¹ = (a, p b; c / p, d)` (`TauCeti.gammaAwayEdgeHom`), and the two homomorphisms
`Γ(N) → Γ_N(R)` are the inclusion and `g ↦ A⁻¹ g A = (a, b / p; p c, d)`
(`TauCeti.gammaAwayVertexHom`).

The proof lets `Γ_N(R)` act on the tree of homothety classes of lattices in `ℚ_p²`
(`TauCeti.gammaAwayTree`). The stabilizer of the class of `ℤ_p²` is `Γ(N)`, because
`ℤ[1/p] ∩ ℤ_p = ℤ`. The class of `ℤ_p ⊕ p ℤ_p = p A⁻¹ ℤ_p²` is a neighbour of it, with stabilizer
`A⁻¹ Γ(N) A`. As `p` does not divide `N`, the group `Γ(N)` maps onto `SL₂(𝔽_p)`, so it permutes the
neighbours of the class of `ℤ_p²` transitively. Hence the edge joining the two classes is a
fundamental domain, and Serre's theorem applies.

## Main definitions

* `TauCeti.GammaOver N R`: the principal congruence subgroup `Γ_N(R)` of `SL₂(R)`.
* `TauCeti.gammaAwayEdgeHom`: the two embeddings of `Γ(N) ∩ Γ₀(p)` in `Γ(N)`.
* `TauCeti.gammaAwayVertexHom`: the two embeddings of `Γ(N)` in `Γ_N(ℤ[1/p])`.
* `TauCeti.gammaAwayTree`, `TauCeti.gammaAwayEdge`: the tree of lattice classes of `ℚ_p²` as a
  `Γ_N(ℤ[1/p])`-tree, and its fundamental edge.
* `TauCeti.gammaAwayAmalgamEquiv`: the isomorphism of the amalgam with `Γ_N(ℤ[1/p])`.

## Main results

* `TauCeti.range_gammaAwayVertexHom`: the images of the two embeddings of `Γ(N)` are the
  stabilizers of the two endpoints of the fundamental edge.
* `TauCeti.range_ofGamma_comp_inclusion`: the image of `Γ(N) ∩ Γ₀(p)` is the stabilizer of the
  fundamental edge.
* `TauCeti.lift_gammaAwayVertexHom_bijective`: the homomorphism from the amalgam to `Γ_N(ℤ[1/p])`
  is bijective.

## References

* J.-P. Serre, *Trees*, Springer (1980), Chapter I, §4.1, Theorem 6, and Chapter II, §1.4,
  Theorem 3 and Corollary 2.
* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, §4.4.
-/

public section

open Matrix CongruenceSubgroup MulAction
open scoped MatrixGroups Pointwise

namespace TauCeti

/-! ### Principal congruence subgroups over a commutative ring -/

section GammaOver

variable (N : ℕ) (R : Type*) [CommRing R]

/-- The **principal congruence subgroup** `Γ_N(R)` of level `N` in `SL₂(R)`: the kernel of
reduction modulo `N`. -/
def GammaOver : Subgroup SL(2, R) :=
  (SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(N : R)}))).ker

variable {N R}

/-- A matrix lies in `Γ_N(R)` exactly when it is congruent to the identity modulo `N`. -/
theorem mem_gammaOver_iff {g : SL(2, R)} :
    g ∈ GammaOver N R ↔ ∀ i j, (N : R) ∣ g i j - (1 : Matrix (Fin 2) (Fin 2) R) i j := by
  rw [GammaOver, SpecialLinearGroup.mem_ker_map_quotientMk_iff]
  simp_rw [Ideal.mem_span_singleton]

/-- `Γ_N(ℤ)` is `Γ(N)`. -/
theorem gammaOver_int : GammaOver N ℤ = Gamma N := by
  ext g
  simp [mem_gammaOver_iff, Fin.forall_fin_two, ← ZMod.intCast_zmod_eq_zero_iff_dvd, sub_eq_zero,
    and_assoc]

variable (N R) in
/-- The homomorphism `Γ(N) → Γ_N(R)` induced by `ℤ → R`. -/
def GammaOver.ofGamma : Gamma N →* GammaOver N R :=
  ((SpecialLinearGroup.map (Int.castRingHom R)).comp (Gamma N).subtype).codRestrict _ fun γ => by
    refine mem_gammaOver_iff.2 fun i j => ?_
    have hγ : (γ : SL(2, ℤ)) ∈ GammaOver N ℤ := by
      rw [gammaOver_int]
      exact γ.property
    have h := Int.cast_dvd_cast (α := R) _ _ (mem_gammaOver_iff.1 hγ i j)
    simpa [Matrix.one_apply, apply_ite (Int.cast : ℤ → R)] using h

@[simp]
theorem GammaOver.coe_ofGamma (γ : Gamma N) :
    (ofGamma N R γ : SL(2, R)) = SpecialLinearGroup.map (Int.castRingHom R) (γ : SL(2, ℤ)) :=
  (rfl)

/-- Over a ring of characteristic zero, `Γ(N) → Γ_N(R)` is injective. -/
theorem GammaOver.ofGamma_injective [CharZero R] : Function.Injective (ofGamma N R) :=
  fun γ γ' h => Subtype.ext <| SpecialLinearGroup.ext _ _ fun i j => by
    simpa using congrArg (fun g : GammaOver N R => (g : SL(2, R)) i j) h

/-- Conjugation `g ↦ diag(1, u) g diag(1, u)⁻¹` by a unit `u` of `R`, as an endomorphism of
`Γ_N(R)`. -/
def GammaOver.conjDiagonal (u : Rˣ) : GammaOver N R →* GammaOver N R :=
  ((SpecialLinearGroup.conjDiagonal u).comp (GammaOver N R).subtype).codRestrict _ fun g => by
    have hg := MonoidHom.mem_ker.1 g.property
    refine MonoidHom.mem_ker.2 ?_
    rw [MonoidHom.comp_apply, SpecialLinearGroup.map_conjDiagonal, Subgroup.coe_subtype, hg,
      map_one]

@[simp]
theorem GammaOver.coe_conjDiagonal (u : Rˣ) (g : GammaOver N R) :
    (conjDiagonal u g : SL(2, R)) = SpecialLinearGroup.conjDiagonal u g :=
  (rfl)

@[simp]
theorem GammaOver.conjDiagonal_conjDiagonal_inv (u : Rˣ) (g : GammaOver N R) :
    conjDiagonal u (conjDiagonal u⁻¹ g) = g :=
  Subtype.ext (SpecialLinearGroup.conjDiagonal_conjDiagonal_inv u _)

@[simp]
theorem GammaOver.conjDiagonal_inv_conjDiagonal (u : Rˣ) (g : GammaOver N R) :
    conjDiagonal u⁻¹ (conjDiagonal u g) = g :=
  Subtype.ext (SpecialLinearGroup.conjDiagonal_inv_conjDiagonal u _)

end GammaOver

/-! ### The homomorphisms of the amalgam -/

section Homs

variable {N p : ℕ}

/-- The two embeddings of `Γ(N) ∩ Γ₀(p)` in `Γ(N)`, for `p` prime to `N`: the inclusion, and
`g ↦ A g A⁻¹ = (a, p b; c / p, d)` for `A = diag(p, 1)`. -/
def gammaAwayEdgeHom (hpN : p.Coprime N) : Bool → (↥(Gamma N ⊓ Gamma0 p) →* Gamma N)
  | false => Subgroup.inclusion inf_le_left
  | true => ((conjScaleGamma0 dvd_rfl).comp (Subgroup.inclusion inf_le_right)).codRestrict _
      fun g => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := Gamma_mem.1 g.property.1
        obtain ⟨c, hc⟩ := mem_Gamma0_iff_dvd.1 g.property.2
        have hpu : IsUnit (p : ZMod N) := (ZMod.isUnit_iff_coprime p N).2 hpN
        rcases eq_or_ne p 0 with rfl | hp
        · obtain rfl : N = 1 := by simpa using hpN
          exact Gamma_mem.2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
            Subsingleton.elim _ _⟩
        · have hc' : (c : ZMod N) = 0 := by
            rw [hc, Int.cast_mul, Int.cast_natCast] at h₃
            exact hpu.mul_right_eq_zero.1 h₃
          refine Gamma_mem.2 ?_
          simp [h₁, h₂, h₄, hc, hc', hp]

@[simp]
theorem coe_gammaAwayEdgeHom_false (hpN : p.Coprime N) (g : ↥(Gamma N ⊓ Gamma0 p)) :
    (gammaAwayEdgeHom hpN false g : SL(2, ℤ)) = g :=
  (rfl)

@[simp]
theorem coe_gammaAwayEdgeHom_true (hpN : p.Coprime N) (g : ↥(Gamma N ⊓ Gamma0 p)) :
    (gammaAwayEdgeHom hpN true g : SL(2, ℤ)) = conjScaleGamma0 dvd_rfl ⟨g, g.property.2⟩ :=
  (rfl)

variable (p) (R : Type*) [CommRing R] [Algebra ℤ R] [IsLocalization.Away (p : ℤ) R]

/-- The unit `p` of `ℤ[1/p]`. -/
noncomputable def awayUnit : Rˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := R) (p : ℤ)).unit

@[simp]
theorem coe_awayUnit : (awayUnit p R : R) = p := by
  simp [awayUnit]

variable (N) in
/-- The two embeddings of `Γ(N)` in `Γ_N(ℤ[1/p])`: the inclusion, and
`g ↦ A⁻¹ g A = (a, b / p; p c, d)` for `A = diag(p, 1)`. -/
noncomputable def gammaAwayVertexHom : Bool → (Gamma N →* GammaOver N R)
  | false => GammaOver.ofGamma N R
  | true => (GammaOver.conjDiagonal (awayUnit p R)).comp (GammaOver.ofGamma N R)

@[simp]
theorem gammaAwayVertexHom_false : gammaAwayVertexHom N p R false = GammaOver.ofGamma N R :=
  (rfl)

/-- The second embedding of `Γ(N)` is the first followed by conjugation by `diag(1, p)`. -/
theorem gammaAwayVertexHom_true_apply (γ : Gamma N) :
    gammaAwayVertexHom N p R true γ =
      GammaOver.conjDiagonal (awayUnit p R) (GammaOver.ofGamma N R γ) :=
  (rfl)

/-- The second embedding of `Γ(N)` in `Γ_N(ℤ[1/p])` is conjugation by `A⁻¹`, for
`A = diag(p, 1)`: if `g` is the image of `γ` then `A g = γ A`. -/
theorem diagonal_mul_gammaAwayVertexHom_true (γ : Gamma N) :
    diagonal ![(p : R), 1] * ((gammaAwayVertexHom N p R true γ : SL(2, R)) : Matrix _ _ R) =
      ((γ : SL(2, ℤ)) : Matrix _ _ ℤ).map (Int.cast : ℤ → R) * diagonal ![(p : R), 1] := by
  have h : (p : R) * ((awayUnit p R)⁻¹ : Rˣ) = 1 := by
    rw [← coe_awayUnit p R, Units.mul_inv]
  rw [gammaAwayVertexHom_true_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]
  all_goals linear_combination ((γ : SL(2, ℤ)) _ 1 : R) * h

variable {R} in
/-- The two embeddings of `Γ(N) ∩ Γ₀(p)` in `Γ(N)` become equal in `Γ_N(ℤ[1/p])`. -/
theorem gammaAwayVertexHom_comp_edgeHom (hpN : p.Coprime N) (b : Bool) :
    (gammaAwayVertexHom N p R b).comp (gammaAwayEdgeHom hpN b) =
      (GammaOver.ofGamma N R).comp (Subgroup.inclusion inf_le_left) := by
  cases b
  · rfl
  refine MonoidHom.ext fun g => Subtype.ext ((SpecialLinearGroup.conjDiagonal_eq_iff _).2 ?_)
  have hc : (p : R) * (((g : SL(2, ℤ)) 1 0 / p : ℤ) : R) = ((g : SL(2, ℤ)) 1 0 : R) := by
    rw [← Int.cast_natCast, ← Int.cast_mul,
      Int.mul_ediv_cancel' (mem_Gamma0_iff_dvd.1 g.property.2)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm, ← hc]

end Homs

/-! ### The tree and its fundamental edge -/

section Tree

open LatticeClass

variable (N p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [Algebra ℤ R]
  [IsLocalization.Away (p : ℤ) R]

/-- The homomorphism `Γ_N(ℤ[1/p]) → SL₂(ℚ_p)`. -/
noncomputable def gammaAwayToPadic : GammaOver N R →* SL(2, ℚ_[p]) :=
  (SpecialLinearGroup.map (IsLocalization.Away.toPadic p)).comp (GammaOver N R).subtype

/-- The tree of homothety classes of `ℤ_p`-lattices in `ℚ_p²` as a `Γ_N(ℤ[1/p])`-tree. The body
is exposed so that lattice classes are vertices of the tree. -/
@[expose] noncomputable def gammaAwayTree : GTree (GammaOver N R) :=
  gTree ℤ_[p] (gammaAwayToPadic N p R)

variable {N p R}

/-- `Γ_N(ℤ[1/p])` acts on the lattice classes through its homomorphism to `SL₂(ℚ_p)`. -/
theorem gammaAwayTree_smul_vertex (g : GammaOver N R)
    (x : LatticeClass ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p])) :
    HSMul.hSMul (β := (gammaAwayTree N p R).V) g x =
      SpecialLinearGroup.toLin' (gammaAwayToPadic N p R g) • x :=
  (gTree_smul_vertex _ _ _).trans (toGraphIso_apply _ _)

variable (p) in
/-- The unit `p` of `ℚ_p`. -/
private noncomputable abbrev padicUnit : ℚ_[p]ˣ := Units.mk0 p (NeZero.ne _)

/-- The homomorphism to `SL₂(ℚ_p)` turns the second embedding of `Γ(N)` into the conjugate of the
first by `diag(1, p)`. -/
private theorem toLin'_gammaAwayToPadic_conjDiagonal (g : GammaOver N R) :
    SpecialLinearGroup.toLin' (gammaAwayToPadic N p R (GammaOver.conjDiagonal (awayUnit p R) g)) =
      scaleSnd (padicUnit p) * SpecialLinearGroup.toLin' (gammaAwayToPadic N p R g) *
        (scaleSnd (padicUnit p))⁻¹ := by
  have hu : Units.map ((IsLocalization.Away.toPadic p : R →+* ℚ_[p]) : R →* ℚ_[p])
      (awayUnit p R) = padicUnit p :=
    Units.ext (by simp [padicUnit])
  rw [← toLin'_conjDiagonal, ← hu, gammaAwayToPadic, MonoidHom.comp_apply, Subgroup.coe_subtype,
    GammaOver.coe_conjDiagonal, SpecialLinearGroup.map_conjDiagonal]
  rfl

variable (p) in
/-- The class of the lattice `ℤ_p²`. -/
private noncomputable abbrev stdVertex : LatticeClass ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p]) :=
  mk (stdLattice ℤ_[p] ℚ_[p] (Fin 2))

private theorem graph_adj_stdVertex :
    (graph ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p])).Adj (stdVertex p) (scaleSnd (padicUnit p) • stdVertex p) :=
  graph_adj_mk_stdLattice_scaleSnd PadicInt.irreducible_p (by simp [padicUnit])

variable (N p R) in
/-- The fundamental edge of the tree of `Γ_N(ℤ[1/p])`: it joins the class of `ℤ_p²` to the class
of `ℤ_p ⊕ p ℤ_p = diag(1, p) ℤ_p²`. -/
noncomputable def gammaAwayEdge : (gammaAwayTree N p R).E :=
  ⟨(stdVertex p, scaleSnd (padicUnit p) • stdVertex p), graph_adj_stdVertex⟩

/-- The fundamental edge starts at the class of `ℤ_p²`. -/
theorem gammaAwayTree_src_edge :
    (gammaAwayTree N p R).src (gammaAwayEdge N p R) = mk (stdLattice ℤ_[p] ℚ_[p] (Fin 2)) :=
  (rfl)

/-- The fundamental edge ends at the class of `diag(1, p) ℤ_p²`. -/
theorem gammaAwayTree_tgt_edge :
    (gammaAwayTree N p R).tgt (gammaAwayEdge N p R) =
      scaleSnd (Units.mk0 (p : ℚ_[p]) (NeZero.ne _)) • mk (stdLattice ℤ_[p] ℚ_[p] (Fin 2)) :=
  (rfl)

/-- On `Γ(N)`, the homomorphism to `SL₂(ℚ_p)` factors through `SL₂(ℤ_p)`. -/
private theorem gammaAwayToPadic_ofGamma (γ : Gamma N) :
    gammaAwayToPadic N p R (GammaOver.ofGamma N R γ) =
      SpecialLinearGroup.map (algebraMap ℤ_[p] ℚ_[p])
        (SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) (γ : SL(2, ℤ))) := by
  ext i j
  simp [gammaAwayToPadic]

/-- An element of `Γ_N(ℤ[1/p])` fixes the class of `ℤ_p²` exactly when it lies in `Γ(N)`. -/
private theorem toLin'_gammaAwayToPadic_smul_stdVertex_iff (hpN : p.Coprime N)
    {g : GammaOver N R} :
    SpecialLinearGroup.toLin' (gammaAwayToPadic N p R g) • stdVertex p = stdVertex p ↔
      g ∈ (GammaOver.ofGamma N R).range := by
  rw [toLin'_smul_mk_stdLattice_eq_iff]
  constructor
  · intro h
    have hint (i j : Fin 2) : ∃ n : ℤ, (n : R) = (g : SL(2, R)) i j := by
      obtain ⟨z, hz⟩ := (SpecialLinearGroup.mem_range_map_iff
        (IsFractionRing.injective ℤ_[p] ℚ_[p]) _).1 h i j
      refine IsLocalization.Away.exists_intCast_eq_of_norm_toPadic_le_one (p := p) ?_
      exact (congrArg norm hz).symm.trans_le z.norm_le_one
    have : CharZero R := (IsLocalization.Away.toPadic p : R →+* ℚ_[p]).charZero
    obtain ⟨γ, hγ⟩ := (SpecialLinearGroup.mem_range_map_iff
      (f := Int.castRingHom R) Int.cast_injective (g : SL(2, R))).2 hint
    refine ⟨⟨γ, ?_⟩, Subtype.ext hγ⟩
    rw [← gammaOver_int, mem_gammaOver_iff]
    intro i j
    have hij := mem_gammaOver_iff.1 g.property i j
    rw [← hγ] at hij
    have hcast : algebraMap ℤ R N ∣
        algebraMap ℤ R (γ i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
      simpa [Matrix.one_apply, apply_ite (Int.cast : ℤ → R)] using hij
    obtain ⟨n, hn⟩ := (IsLocalization.Away.algebraMap_dvd_algebraMap_iff (p : ℤ)).1 hcast
    exact (Int.isCoprime_iff_gcd_eq_one.2
      (by simpa using hpN.symm)).pow_right.dvd_of_dvd_mul_left hn
  · rintro ⟨γ, rfl⟩
    exact ⟨_, (gammaAwayToPadic_ofGamma γ).symm⟩

/-- **The vertex stabilizers.** The images of the two embeddings of `Γ(N)` in `Γ_N(ℤ[1/p])` are the
stabilizers of the source and of the target of the fundamental edge. -/
theorem range_gammaAwayVertexHom (hpN : p.Coprime N) (b : Bool) :
    (gammaAwayVertexHom N p R b).range =
      stabilizer (GammaOver N R) ((gammaAwayTree N p R).endpoint (gammaAwayEdge N p R) b) := by
  ext g
  rw [mem_stabilizer_iff]
  cases b
  · exact ((gammaAwayTree_smul_vertex g _).congr_left.trans
      (toLin'_gammaAwayToPadic_smul_stdVertex_iff hpN)).symm
  · -- Conjugate by `diag(1, p)`.
    obtain ⟨g, rfl⟩ : ∃ g', GammaOver.conjDiagonal (awayUnit p R) g' = g :=
      ⟨_, GammaOver.conjDiagonal_conjDiagonal_inv _ g⟩
    refine Iff.trans ?_ (gammaAwayTree_smul_vertex _ _).congr_left.symm
    change _ ↔ _ • scaleSnd (padicUnit p) • stdVertex p = scaleSnd (padicUnit p) • stdVertex p
    rw [toLin'_gammaAwayToPadic_conjDiagonal, ← mul_smul, inv_mul_cancel_right, mul_smul,
      smul_left_cancel_iff, toLin'_gammaAwayToPadic_smul_stdVertex_iff hpN]
    exact exists_congr fun γ => (Function.LeftInverse.injective
      (GammaOver.conjDiagonal_inv_conjDiagonal (awayUnit p R))).eq_iff

/-- **The edge stabilizer.** The image of `Γ(N) ∩ Γ₀(p)` in `Γ_N(ℤ[1/p])` is the stabilizer of the
fundamental edge. -/
theorem range_ofGamma_comp_inclusion (hpN : p.Coprime N) :
    ((GammaOver.ofGamma N R).comp
      (Subgroup.inclusion (inf_le_left : Gamma N ⊓ Gamma0 p ≤ Gamma N))).range =
      stabilizer (GammaOver N R) (gammaAwayEdge N p R) := by
  ext g
  have hiff : g ∈ stabilizer (GammaOver N R) (gammaAwayEdge N p R) ↔
      g ∈ (gammaAwayVertexHom N p R false).range ∧ g ∈ (gammaAwayVertexHom N p R true).range := by
    rw [range_gammaAwayVertexHom hpN, range_gammaAwayVertexHom hpN]
    exact gTree_smul_dart_eq_iff _ g _ _
  rw [hiff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨_, DFunLike.congr_fun (gammaAwayVertexHom_comp_edgeHom p hpN false) x⟩,
      ⟨_, DFunLike.congr_fun (gammaAwayVertexHom_comp_edgeHom p hpN true) x⟩⟩
  · rintro ⟨⟨γ, rfl⟩, γ', h⟩
    have : CharZero R := (IsLocalization.Away.toPadic p : R →+* ℚ_[p]).charZero
    -- The lower left entry of `γ = A⁻¹ γ' A` is `p` times that of `γ'`.
    refine ⟨⟨γ, γ.property, mem_Gamma0_iff_dvd.2 ⟨(γ' : SL(2, ℤ)) 1 0, ?_⟩⟩, rfl⟩
    have h10 := congrArg (fun g : GammaOver N R => (g : SL(2, R)) 1 0) h
    simp only [gammaAwayVertexHom_true_apply] at h10
    refine Int.cast_injective (α := R) ?_
    simpa using h10.symm

/-- `Γ(N)` permutes the neighbours of the class of `ℤ_p²` transitively. -/
private theorem exists_ofGamma_smul_eq (hpN : p.Coprime N)
    {y z : LatticeClass ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p])}
    (hy : (graph ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p])).Adj (stdVertex p) y)
    (hz : (graph ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p])).Adj (stdVertex p) z) :
    ∃ γ : Gamma N, SpecialLinearGroup.toLin'
      (gammaAwayToPadic N p R (GammaOver.ofGamma N R γ)) • y = z := by
  have hS : ((Gamma N).map (SpecialLinearGroup.map (Int.castRingHom ℤ_[p]))).map
      (SpecialLinearGroup.map (IsLocalRing.residue ℤ_[p])) = ⊤ := by
    refine eq_top_iff.2 fun A _ => ?_
    obtain ⟨γ, hγ, hA⟩ := exists_mem_Gamma_map_intCast_zmod_eq hpN
      (SpecialLinearGroup.map (PadicInt.residueField (p := p) : _ →+* ZMod p) A)
    refine ⟨_, ⟨γ, hγ, rfl⟩, SpecialLinearGroup.ext _ _ fun i j =>
      (PadicInt.residueField (p := p)).injective ?_⟩
    simpa using congrArg (fun g : SL(2, ZMod p) => g i j) hA
  obtain ⟨_, ⟨γ, hγ, rfl⟩, h⟩ := exists_mem_smul_eq_of_adj_stdLattice hS hy hz
  exact ⟨⟨γ, hγ⟩, by rw [gammaAwayToPadic_ofGamma]; exact h⟩

/-! ### The amalgam -/

/-- **Principal-level Ihara theorem.** For a prime `p` not dividing `N`, the homomorphism
`Γ(N) ∗_{Γ(N) ∩ Γ₀(p)} Γ(N) → Γ_N(ℤ[1/p])` given by the inclusion on the first factor and by
`g ↦ A⁻¹ g A` on the second, for `A = diag(p, 1)`, is bijective. -/
theorem lift_gammaAwayVertexHom_bijective (hpN : p.Coprime N) :
    Function.Bijective (Monoid.PushoutI.lift (gammaAwayVertexHom N p R)
      ((GammaOver.ofGamma N R).comp (Subgroup.inclusion inf_le_left))
      (gammaAwayVertexHom_comp_edgeHom p hpN)) := by
  have : CharZero R := (IsLocalization.Away.toPadic p : R →+* ℚ_[p]).charZero
  have hinj := GammaOver.ofGamma_injective (N := N) (R := R)
  have hconj : Function.Injective (GammaOver.conjDiagonal (N := N) (awayUnit p R)) :=
    Function.LeftInverse.injective (GammaOver.conjDiagonal_inv_conjDiagonal _)
  refine (gammaAwayTree N p R).lift_bijective (gammaAwayEdge N p R) _ ?_
    (range_gammaAwayVertexHom hpN) (range_ofGamma_comp_inclusion hpN) ?_ ?_
  · rintro (_ | _)
    exacts [hinj, hconj.comp hinj]
  · intro d hd
    obtain ⟨γ, hγ⟩ := exists_ofGamma_smul_eq (R := R) hpN graph_adj_stdVertex
      (z := d.snd) (by rw [show stdVertex p = d.fst from hd.symm]; exact d.adj)
    have hsrc : GammaOver.ofGamma N R γ ∈ stabilizer _ _ :=
      (range_gammaAwayVertexHom (R := R) hpN false).le ⟨γ, rfl⟩
    exact ⟨_, hsrc, (gTree_smul_dart_eq_iff _ _ _ _).2
      ⟨hsrc.trans hd.symm, (gammaAwayTree_smul_vertex _ _).trans hγ⟩⟩
  · -- Conjugating by `diag(1, p)` reduces the target to the source.
    intro d hd
    set D := scaleSnd (padicUnit p)
    have hadj {y : LatticeClass ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p])}
        (hy : (graph ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p])).Adj (D • stdVertex p) y) :
        (graph ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p])).Adj (stdVertex p) (D⁻¹ • y) := by
      rwa [← graph_adj_smul_iff D, smul_inv_smul]
    obtain ⟨γ, hγ⟩ := exists_ofGamma_smul_eq (R := R) hpN (hadj graph_adj_stdVertex.symm)
      (hadj (y := d.snd) (by
        rw [show D • stdVertex p = d.fst from hd.symm]
        exact d.adj))
    have htgt : gammaAwayVertexHom N p R true γ ∈ stabilizer _ _ :=
      (range_gammaAwayVertexHom (R := R) hpN true).le ⟨γ, rfl⟩
    refine ⟨_, htgt, (gTree_smul_dart_eq_iff _ _ _ _).2
      ⟨htgt.trans hd.symm, (gammaAwayTree_smul_vertex _ (stdVertex p)).trans ?_⟩⟩
    rw [gammaAwayVertexHom_true_apply, toLin'_gammaAwayToPadic_conjDiagonal, mul_smul, mul_smul,
      hγ, smul_inv_smul]
    rfl

variable (R) in
/-- **`Γ_N(ℤ[1/p])` is an amalgam.** For a prime `p` not dividing `N` and `A = diag(p, 1)`, the
isomorphism `Γ(N) ∗_{Γ(N) ∩ Γ₀(p)} A⁻¹ Γ(N) A ≃ Γ_N(ℤ[1/p])`. The second factor is written as
`Γ(N)`, through `g ↦ A⁻¹ g A`. -/
noncomputable def gammaAwayAmalgamEquiv (hpN : p.Coprime N) :
    Monoid.PushoutI (gammaAwayEdgeHom hpN) ≃* GammaOver N R :=
  MulEquiv.ofBijective _ (lift_gammaAwayVertexHom_bijective hpN)

@[simp]
theorem gammaAwayAmalgamEquiv_of (hpN : p.Coprime N) (b : Bool) (γ : Gamma N) :
    gammaAwayAmalgamEquiv R hpN (Monoid.PushoutI.of b γ) = gammaAwayVertexHom N p R b γ :=
  Monoid.PushoutI.lift_of _ _ (gammaAwayVertexHom_comp_edgeHom p hpN) γ

@[simp]
theorem gammaAwayAmalgamEquiv_base (hpN : p.Coprime N) (γ : ↥(Gamma N ⊓ Gamma0 p)) :
    gammaAwayAmalgamEquiv R hpN (Monoid.PushoutI.base _ γ) =
      GammaOver.ofGamma N R (Subgroup.inclusion inf_le_left γ) :=
  Monoid.PushoutI.lift_base _ _ (gammaAwayVertexHom_comp_edgeHom p hpN) γ

end Tree

end TauCeti
