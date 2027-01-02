/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.GaloisAction
public import TauCeti.AlgebraicGeometry.AbelianVariety.Torsion.DivisionField
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Descent
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Divisibility
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Finite
import TauCeti.RingTheory.RootsOfUnity.Congruence

/-!
# Homomorphisms of abelian varieties with full level structure

Let `A` and `B` be abelian varieties over a field `K`, and let `n` be an integer that is nonzero in
`K` and satisfies `|n| ≥ 3`. If all geometric `n`-torsion points of `A` and `B` are defined over
`K`, then every homomorphism from `A` to `B` over an extension of `K` is defined over `K`. For
arbitrary `A` and `B` it follows that every homomorphism over an extension of `K(A[n], B[n])` is
defined over `K(A[n], B[n])`; in particular all geometric endomorphisms of `A` are defined over the
division field `K(A[n])`.

For the proof, assume that all geometric `n`-torsion points of `A` and `B` are defined over `K`, and
let `σ` be an automorphism of a separable closure `Kˢ` of `K`. By assumption `σ` fixes the
`n`-torsion points of `A` and `B`, so for every `f : A_{Kˢ} ⟶ B_{Kˢ}` the homomorphism `σ(f) - f`
vanishes on the `n`-torsion points. As `[n]` is étale, `σ(f) - f` is divisible by `n`. Hence `σ`
acts on the lattice `Hom(A_{Kˢ}, B_{Kˢ})` with finite order and is congruent to the identity modulo
`n`. By the lemma of Minkowski and Serre, for `|n| ≥ 3` it acts trivially, so `f` is defined over
`K` by Galois descent. Finally Chow's theorem compares `Kˢ` with an arbitrary extension of `K`.

The bound on `n` cannot be weakened to `|n| ≥ 2`. Inversion acts trivially on the `2`-torsion, so a
nonzero abelian variety `A` and its twist `B` by a quadratic character have isomorphic `2`-torsion.
If this torsion is rational, `B` is isomorphic to `A` over a quadratic extension, but the
isomorphism is carried to its negative by the nontrivial automorphism.

## Main results

* `AbelianVariety.smul_eq_self_of_forall_torsionBy`: an automorphism that fixes the `n`-torsion
  points of `A` and `B` acts trivially on homomorphisms.
* `AbelianVariety.Hom.baseChange_bijective_of_torsionBy_le_range`: if the geometric `n`-torsion of
  `A` and `B` is rational, every homomorphism over an extension of `K` is defined over `K`.
* `AbelianVariety.End.baseChange_bijective_of_torsionBy_le_range`: the same for the endomorphism
  ring.
* `AbelianVariety.homMapField_bijective_of_divisionField_le`: if a field `E` contains `K(A[n])` and
  `K(B[n])`, every homomorphism over an extension of `E` is defined over `E`.
* `AbelianVariety.End.mapField_bijective_of_divisionField_le`: if `E` contains `K(A[n])`, every
  endomorphism of `A` over an extension of `E` is defined over `E`.

## References

* J. S. Milne, *Abelian Varieties*, version 2.00 (2008), Lemma 14.5.
* A. Silverberg, *Fields of definition for homomorphisms of abelian varieties*, J. Pure Appl.
  Algebra 77 (1992), 253–262.
* J. Tsimerman, *The André-Oort conjecture for `𝒜_g`*, Ann. of Math. 187 (2018), 379–390, proof of
  Lemma 4.1.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K} {Ω : Type u} [Field Ω] [Algebra K Ω]
  {n : ℤ}

/-- If an automorphism `σ` of a separably closed extension `Ω` of `K` fixes the `n`-torsion points
of `A` and `B`, and `n` is nonzero in `K`, then `σ` acts on `Hom(A_Ω, B_Ω)` as the identity modulo
`n`. The group law on homomorphisms is written multiplicatively. -/
theorem exists_smul_div_eq_zpow [IsSepClosed Ω] (hn : (n : K) ≠ 0) (σ : Gal(Ω/K))
    (hA : ∀ P ∈ AddSubgroup.torsionBy (A.Points Ω) n, Points.map σ.toAlgHom P = P)
    (hB : ∀ P ∈ AddSubgroup.torsionBy (B.Points Ω) n, Points.map σ.toAlgHom P = P)
    (f : A.baseChange Ω ⟶ B.baseChange Ω) : ∃ h : A.baseChange Ω ⟶ B.baseChange Ω,
      σ • f / f = h ^ n := by
  have := (A.baseChange Ω).etale_mulBy_of_intCast_ne_zero (n := n)
    (by simpa using (map_ne_zero (algebraMap K Ω)).mpr hn)
  obtain ⟨h, hh, -⟩ := (existsUnique_comp_mulBy_eq_iff_of_etale (n := n) Ω (σ • f / f)).mpr
    fun x hx ↦ by
      -- `P` is an `n`-torsion point, so `σ` fixes `P` and its image under `f`.
      let P : (A.baseChange Ω).Points Ω := .ofMul x
      have hP : n • P = 0 := by rw [← ofMul_zpow, hx, ofMul_one]
      have hP' : Points.baseChangeEquiv A Ω Ω P ∈ AddSubgroup.torsionBy (A.Points Ω) n :=
        (Submodule.mem_torsionBy_iff n _).mpr (by rw [← map_zsmul, hP, map_zero])
      have hfP : Points.baseChangeEquiv B Ω Ω (Points.mapHom Ω f P) ∈
          AddSubgroup.torsionBy (B.Points Ω) n :=
        (Submodule.mem_torsionBy_iff n _).mpr (by
          rw [← map_zsmul, ← map_zsmul, hP, map_zero, map_zero])
      have key := Points.baseChangeEquiv_mapHom_homMapField σ.toAlgHom f P
      rw [hA _ hP', hB _ hfP, AddEquiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq,
        homMapField_algEquiv] at key
      have key' := congrArg Additive.toMul key
      rw [Points.toMul_mapHom, Points.toMul_mapHom] at key'
      rw [Hom.toOverHom_div, GrpObj.comp_div, div_eq_one]
      simpa only [P, toMul_ofMul] using key'
  exact ⟨h, by rw [← hh, mulBy_eq_zpow, Hom.comp_zpow, Category.comp_id]⟩

/-- **An automorphism that fixes the `n`-torsion points acts trivially on homomorphisms**, for
`|n| ≥ 3` nonzero in `K`. Here `σ` is an automorphism of a separably closed extension `Ω` of `K` and
fixes the `n`-torsion points of `A` and `B` with values in `Ω`. -/
theorem smul_eq_self_of_forall_torsionBy [IsSepClosed Ω] (hn₃ : 3 ≤ |n|) (hn : (n : K) ≠ 0)
    (σ : Gal(Ω/K))
    (hA : ∀ P ∈ AddSubgroup.torsionBy (A.Points Ω) n, Points.map σ.toAlgHom P = P)
    (hB : ∀ P ∈ AddSubgroup.torsionBy (B.Points Ω) n, Points.map σ.toAlgHom P = P)
    (f : A.baseChange Ω ⟶ B.baseChange Ω) : σ • f = f := by
  choose h hh using exists_smul_div_eq_zpow (A := A) (B := B) hn σ hA hB
  let b := Module.Free.chooseBasis ℤ (Additive (A.baseChange Ω ⟶ B.baseChange Ω))
  let π := b.constr ℤ fun i ↦ Additive.ofMul (h (b i).toMul)
  have hσ : Representation.ofMulDistribMulAction Gal(Ω/K) (A.baseChange Ω ⟶ B.baseChange Ω) σ =
      1 := by
    refine eq_one_of_isOfFinOrder_of_sub_one_eq_intCast_mul (π := π)
      (Algebra.IsIntegral.isIntegral π) hn₃ (isOfFinOrder_ofMulDistribMulAction_gal σ)
      (b.ext fun i ↦ ?_)
    simpa [π, b.constr_basis] using congrArg Additive.ofMul (hh (b i).toMul)
  have hf := LinearMap.congr_fun hσ (.ofMul f)
  rwa [Representation.ofMulDistribMulAction_apply_apply, one_apply_eq_self, toMul_ofMul,
    Additive.ofMul.apply_eq_iff_eq] at hf

/-- The descent step: homomorphisms over the separable closure of `K` in `Ω` are defined over `K` if
the `n`-torsion points of `A` and `B` are. -/
private theorem exists_hom_baseChange_separableClosure_eq [IsSepClosed Ω]
    (hn₃ : 3 ≤ |n|) (hn : (n : K) ≠ 0)
    (hA : AddSubgroup.torsionBy (A.Points Ω) n ≤ (Points.map (Algebra.ofId K Ω)).range)
    (hB : AddSubgroup.torsionBy (B.Points Ω) n ≤ (Points.map (Algebra.ofId K Ω)).range)
    (f : A.baseChange (separableClosure K Ω) ⟶ B.baseChange (separableClosure K Ω)) :
    ∃ g : A ⟶ B, Hom.baseChange g (separableClosure K Ω) = f := by
  let F := separableClosure K Ω
  have : IsSepClosed F := (separableClosure.isSepClosure K Ω).sep_closed
  -- A torsion point over `F` comes from `K`, so it is fixed by every automorphism.
  have hfix {C : AbelianVariety K}
      (hC : AddSubgroup.torsionBy (C.Points Ω) n ≤ (Points.map (Algebra.ofId K Ω)).range)
      (σ : Gal(F/K)) : ∀ P ∈ AddSubgroup.torsionBy (C.Points F) n,
        Points.map σ.toAlgHom P = P := by
    intro P hP
    obtain ⟨Q, hQ⟩ := hC (x := Points.map F.val P) (by
      refine (Submodule.mem_torsionBy_iff n _).mpr ?_
      rw [← map_zsmul, (Submodule.mem_torsionBy_iff n P).mp hP, map_zero])
    obtain rfl : Points.map (Algebra.ofId K F) Q = P :=
      Points.map_injective F.val F.val.injective (by
        rw [← hQ, Points.map_map]
        exact Points.map_congr (fun _ ↦ rfl) Q)
    rw [Points.map_map]
    exact Points.map_congr (fun x ↦ σ.commutes x) Q
  exact exists_hom_baseChange_eq_iff.mpr fun σ ↦
    smul_eq_self_of_forall_torsionBy hn₃ hn σ (hfix hA σ) (hfix hB σ) f

/-- **Homomorphisms between abelian varieties with full level structure are defined over the ground
field.** Let `n` be an integer with `|n| ≥ 3` that is nonzero in `K`, and suppose that the
`n`-torsion points of `A` and `B` with values in a separably closed extension `Ω` of `K` are defined
over `K`. Then for every field extension `L / K`, every homomorphism `A_L ⟶ B_L` is the base change
of a unique homomorphism `A ⟶ B`. -/
theorem Hom.baseChange_bijective_of_torsionBy_le_range (Ω : Type u) [Field Ω] [Algebra K Ω]
    [IsSepClosed Ω] (hn₃ : 3 ≤ |n|) (hn : (n : K) ≠ 0)
    (hA : AddSubgroup.torsionBy (A.Points Ω) n ≤ (Points.map (Algebra.ofId K Ω)).range)
    (hB : AddSubgroup.torsionBy (B.Points Ω) n ≤ (Points.map (Algebra.ofId K Ω)).range)
    (L : Type u) [Field L] [Algebra K L] :
    Function.Bijective fun f : A ⟶ B ↦ Hom.baseChange f L := by
  refine ⟨Hom.baseChange_injective A B L, fun f ↦ ?_⟩
  -- Compare `L` and the separable closure `F` of `K` in `Ω` in an algebraic closure `M` of `L`.
  let F := separableClosure K Ω
  let M := AlgebraicClosure L
  let j : L →ₐ[K] M := IsScalarTower.toAlgHom K L M
  let τ : F →ₐ[K] M := IsAlgClosed.lift
  have : IsSepClosed F := (separableClosure.isSepClosure K Ω).sep_closed
  obtain ⟨g', hg'⟩ := (homMapField_bijective_of_geometricallyConnected τ).2 (homMapField j f)
  obtain ⟨g, rfl⟩ := exists_hom_baseChange_separableClosure_eq hn₃ hn hA hB g'
  exact ⟨g, homMapField_injective j (by
    rw [← hg', homMapField_baseChange, homMapField_baseChange])⟩

/-- **Every homomorphism is defined over `K(A[n], B[n])`.** Let `n` be an integer with `|n| ≥ 3`
that is nonzero in `K`, and let `E` be an extension of `K` in `Kˢ` containing the division fields
`K(A[n])` and `K(B[n])`, for instance their compositum. Then for every map `τ` of `E` to an
extension `L` of `K`, such as the inclusion in an algebraic closure, every homomorphism `A_L ⟶ B_L`
comes from a unique homomorphism `A_E ⟶ B_E`. -/
theorem homMapField_bijective_of_divisionField_le (hn₃ : 3 ≤ |n|) (hn : (n : K) ≠ 0)
    {E : IntermediateField K (SeparableClosure K)} (hA : A.divisionField n ≤ E)
    (hB : B.divisionField n ≤ E) {L : Type u} [Field L] [Algebra K L] (τ : E →ₐ[K] L) :
    Function.Bijective (homMapField τ : (A.baseChange E ⟶ B.baseChange E) → _) := by
  let := τ.toRingHom.toAlgebra
  have : IsScalarTower K E L := .of_algHom τ
  -- Over `E`, the `n`-torsion points are rational.
  have hE {C : AbelianVariety K} (hC : C.divisionField n ≤ E) :
      AddSubgroup.torsionBy ((C.baseChange E).Points (SeparableClosure K)) n ≤
        (Points.map (Algebra.ofId E (SeparableClosure K))).range := by
    intro P hP
    obtain ⟨Q, hQ⟩ := divisionField_le_iff.mp hC
      (x := Points.baseChangeEquiv C E (SeparableClosure K) P)
      ((Submodule.mem_torsionBy_iff n _).mpr (by
        rw [← map_zsmul, (Submodule.mem_torsionBy_iff n P).mp hP, map_zero]))
    refine ⟨(Points.baseChangeEquiv C E E).symm Q,
      (Points.baseChangeEquiv C E (SeparableClosure K)).injective ?_⟩
    rw [Points.baseChangeEquiv_map, AddEquiv.apply_symm_apply, ← hQ]
    exact Points.map_congr (fun _ ↦ rfl) Q
  have hτ : IsScalarTower.toAlgHom K E L = τ := AlgHom.ext fun _ ↦ rfl
  rw [← hτ]
  exact homMapField_toAlgHom_bijective_iff.mpr <|
    Hom.baseChange_bijective_of_torsionBy_le_range (SeparableClosure K) hn₃
      (by simpa using (map_ne_zero (algebraMap K E)).mpr hn) (hE hA) (hE hB) L

/-- **Endomorphisms of an abelian variety with full level structure are defined over the ground
field.** Let `n` be an integer with `|n| ≥ 3` that is nonzero in `K`, and suppose that the
`n`-torsion points of `A` with values in a separably closed extension `Ω` of `K` are defined over
`K`. Then `End(A) → End(A_L)` is bijective for every field extension `L / K`. -/
theorem End.baseChange_bijective_of_torsionBy_le_range (Ω : Type u) [Field Ω] [Algebra K Ω]
    [IsSepClosed Ω] (hn₃ : 3 ≤ |n|) (hn : (n : K) ≠ 0)
    (hA : AddSubgroup.torsionBy (A.Points Ω) n ≤ (Points.map (Algebra.ofId K Ω)).range)
    (L : Type u) [Field L] [Algebra K L] :
    Function.Bijective (End.baseChange A L) := by
  refine ⟨End.baseChange_injective, fun x ↦ ?_⟩
  obtain ⟨g, hg⟩ := (Hom.baseChange_bijective_of_torsionBy_le_range Ω hn₃ hn hA hA L).2
    (End.toHom x)
  exact ⟨End.ofHom g, End.toHom_injective (by simpa using hg)⟩

/-- **Every endomorphism of `A` is defined over `K(A[n])`.** Let `n` be an integer with `|n| ≥ 3`
that is nonzero in `K`, and let `E` be an extension of `K` in `Kˢ` containing the division field
`K(A[n])`. Then for every map `τ` of `E` to an extension `L` of `K`, such as the inclusion in an
algebraic closure, `End(A_E) → End(A_L)` is bijective. -/
theorem End.mapField_bijective_of_divisionField_le (hn₃ : 3 ≤ |n|) (hn : (n : K) ≠ 0)
    {E : IntermediateField K (SeparableClosure K)} (hA : A.divisionField n ≤ E) {L : Type u}
    [Field L] [Algebra K L] (τ : E →ₐ[K] L) : Function.Bijective (End.mapField A τ) := by
  refine ⟨End.mapField_injective τ, fun x ↦ ?_⟩
  obtain ⟨g, hg⟩ := (homMapField_bijective_of_divisionField_le hn₃ hn hA hA τ).2 (End.toHom x)
  exact ⟨End.ofHom g, End.toHom_injective (by simpa using hg)⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
