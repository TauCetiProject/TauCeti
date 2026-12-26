/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
public import TauCeti.KnotTheory.Grid.CyclicInterval.Basic
public import TauCeti.LinearAlgebra.Matrix.WeightSupport.Cyclic.CoordinateRing.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.LocalProperties.Reduced
import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Columns
import TauCeti.AlgebraicGeometry.Morphisms.LocalLift
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.Data.ZMod.Basic
import TauCeti.KnotTheory.Grid.CyclicInterval.Rotate
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.RingTheory.LocalRing.Localization
import TauCeti.RingTheory.LocalRing.ResidueField.Pi

/-!
# The standard chain incidence scheme and cyclic families of matrices

Let `O` be a commutative ring, `π ∈ O`, and let `a : Fin r → Fin h` be strictly increasing. For a
quotient rank `q`, the incidence scheme `TauCeti.AlgebraicGeometry.standardChainScheme O π q a`
classifies the families `F_i ⊆ A^h`, `i ∈ ℤ/r`, of kernels of quotients of rank `q` that are
compatible with the transitions of the standard periodic lattice chain `a`. This file reduces its
flatness, and the reducedness of its base changes, to the same properties of an explicit affine
scheme that depends only on `r`, `q` and `π`, and not on `h` or `a`: the scheme of families
`C_0, …, C_{r-1}` of `q × q` matrices all of whose composites `C_i C_{i+1} ⋯ C_{i+r-1}` once around
the cycle are `π`, with coordinate ring `Matrix.CyclicCoordinateRing O r (Fin q) π`.

## The proof

Over a local `O`-algebra `A`, every `F_i` is the kernel of a map `A^h → A^q` with columns
`U_i(k)`, and compatibility with the `i`th transition says that `D_i(k) U_i(k) = C_i U_{i+1}(k)` for
a square matrix `C_i`, where `D_i(k)` is `π` if `i` is the unique step `s(k)` that rescales the
basis vector `e_k`, and `1` otherwise. As the `D_i` multiply to `π` and the columns span, each
composite of the `C_i` once around the cycle is `π`. Away from `s(k)` the equations determine the
`k`th columns from that at `s(k)`: `U_i(k) = C_i C_{i+1} ⋯ C_{s(k)-1} y_k` with `y_k = U_{s(k)}(k)`.
Conversely, any matrices `C_i` with composites `π` and any vectors `y_k` give columns satisfying the
equations.

So every point over `A` comes from a localization of a polynomial ring over
`Matrix.CyclicCoordinateRing O r (Fin q) π`. These localizations do not give open subschemes of the
incidence scheme, since changing the bases of the quotients changes the `C_i` and `y_k` but not the
point. But every morphism from the spectrum of a local ring to the incidence scheme lifts to one of
them, and that is enough to descend flatness and reducedness.

## Main definitions

* `TauCeti.AlgebraicGeometry.standardChainColumn T s y`: the columns obtained from a matrix `T` of
  degree one, with the blocks `C_i`, and the vectors `y k`.

## Main results

* `TauCeti.AlgebraicGeometry.standardChainDiag_smul_standardChainColumn`,
  `TauCeti.AlgebraicGeometry.standardChainColumn_cyclicBlockMatrix`,
  `TauCeti.AlgebraicGeometry.cyclicBlockMatrix_pow_eq_smul_one_of_span_eq_top`: these columns
  satisfy the equations of the chain if `T ^ r = π`; conversely, columns satisfying the equations
  are of this form, with `T ^ r = π` if they span.
* `TauCeti.AlgebraicGeometry.flat_standardChainScheme_hom_of_flat`: the incidence scheme is flat if
  the coordinate ring of the cyclic families of matrices is.
* `TauCeti.AlgebraicGeometry.isReduced_pullback_standardChainScheme_hom`,
  `TauCeti.AlgebraicGeometry.geometricallyReduced_standardChainScheme_hom`,
  `TauCeti.AlgebraicGeometry.isReduced_standardChainScheme_left`: the same for reducedness of its
  base changes, of its geometric fibres and of the scheme itself.
* `TauCeti.AlgebraicGeometry.isSchemeTheoreticallyDominant_pullback_fst_standardChainScheme`,
  `TauCeti.AlgebraicGeometry.ker_pullback_fst_comp_transitionSchemeι_standardChainTransition`: if
  the incidence scheme is flat, then its generic fibre is schematically dense, so it is the
  schematic closure of its generic fibre in the product of the Grassmannians.

## References

* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*, Math. Ann. 321
  (2001), §4, for the incidence scheme, its local equations and the flatness theorem in every rank.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct Matrix

namespace TauCeti.AlgebraicGeometry

variable {h r q : ℕ}

/-! ### Columns satisfying the equations of the chain -/

section Column

variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] (π : O) {a : Fin r → Fin h}
  {s : Fin h → Fin r}

/-- The columns obtained from a matrix `T` of degree one and vectors `y k`: the `k`th column at the
index `i` is the `i`th component of `T ^ n (y k)`, where `n` is the number of steps from `i` to the
index `s k` of the transition that rescales the basis vector `k`. -/
noncomputable def standardChainColumn (T : Matrix (Fin r × Fin q) (Fin r × Fin q) A)
    (s : Fin h → Fin r) (y : Fin h → Fin r × Fin q → A) (i : Fin r) (k : Fin h) (x : Fin q) : A :=
  (T ^ (Grid.cIco i (s k)).card *ᵥ y k) (i, x)

/-- The entries of the columns obtained from `T` and `y`. -/
theorem standardChainColumn_apply (T : Matrix (Fin r × Fin q) (Fin r × Fin q) A)
    (s : Fin h → Fin r) (y : Fin h → Fin r × Fin q → A) (i : Fin r) (k : Fin h) (x : Fin q) :
    standardChainColumn T s y i k x = (T ^ (Grid.cIco i (s k)).card *ᵥ y k) (i, x) :=
  (rfl)

/-- The `k`th column at the index `s k` is the component of `y k` at `s k`. -/
@[simp]
theorem standardChainColumn_apply_self (T : Matrix (Fin r × Fin q) (Fin r × Fin q) A)
    (s : Fin h → Fin r) (y : Fin h → Fin r × Fin q → A) (k : Fin h) (x : Fin q) :
    standardChainColumn T s y (s k) k x = y k (s k, x) := by
  simp [standardChainColumn_apply]

/-- Applying a ring homomorphism to the columns obtained from `T` and `y` applies it to `T` and
`y`. -/
theorem comp_standardChainColumn {B : Type*} [CommRing B] (f : A →+* B)
    (T : Matrix (Fin r × Fin q) (Fin r × Fin q) A) (s : Fin h → Fin r)
    (y : Fin h → Fin r × Fin q → A) (i : Fin r) (k : Fin h) :
    f ∘ standardChainColumn T s y i k = standardChainColumn (T.map f) s (fun k ↦ f ∘ y k) i k := by
  ext x
  rw [Function.comp_apply, standardChainColumn, standardChainColumn, f.map_mulVec,
    ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_pow]

/-- The block of `T` from the `(i + 1)`st to the `i`th summand sends the `k`th column at `i + 1` to
the `i`th component of `T ^ (n + 1) (y k)`, where `n` is the number of steps from `i + 1` to
`s k`. -/
theorem mulVec_standardChainColumn {T : Matrix (Fin r × Fin q) (Fin r × Fin q) A}
    (hT : T ∈ weightSubmodule A (cyclicBlockDegree r (Fin q)) 1) (y : Fin h → Fin r × Fin q → A)
    (i : Fin r) (k : Fin h) (x : Fin q) :
    ((of fun x y ↦ T (i, x) (finRotate r i, y)) *ᵥ standardChainColumn T s y (finRotate r i) k) x =
      (T ^ ((Grid.cIco (finRotate r i) (s k)).card + 1) *ᵥ y k) (i, x) := by
  rw [pow_succ', ← mulVec_mulVec, mulVec_apply_of_mem_weightSubmodule_cyclicBlockDegree hT]
  simp only [standardChainColumn, mulVec, dotProduct]

/-- If `T ^ r = π`, the columns obtained from `T` satisfy the equations of the chain. -/
theorem standardChainDiag_smul_standardChainColumn (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    {T : Matrix (Fin r × Fin q) (Fin r × Fin q) A}
    (hT : T ∈ weightSubmodule A (cyclicBlockDegree r (Fin q)) 1)
    (hTr : T ^ r = algebraMap O A π • 1) (y : Fin h → Fin r × Fin q → A) (i : Fin r) (k : Fin h) :
    algebraMap O A (standardChainDiag π a i k) • standardChainColumn T s y i k =
      (of fun x y ↦ T (i, x) (finRotate r i, y)) *ᵥ
        standardChainColumn T s y (finRotate r i) k := by
  ext x
  rw [mulVec_standardChainColumn hT, Pi.smul_apply, standardChainColumn]
  by_cases hik : i = s k
  · rw [standardChainDiag_of_mem π ((hs i k).2 hik), ← hik, Grid.card_cIco_finRotate_self_add_one,
      hTr, Grid.cIco_self, Finset.card_empty, pow_zero, smul_mulVec, Pi.smul_apply]
  · rw [standardChainDiag_of_notMem π (mt (hs i k).1 hik), map_one, one_smul,
      Grid.card_cIco_finRotate_add_one hik]

variable {U : Fin r → Fin h → Fin q → A} {C : Fin r → Matrix (Fin q) (Fin q) A}

/-- Columns that satisfy the equations of the chain with the matrices `C` are obtained from the
matrix with blocks `C`. -/
theorem standardChainColumn_cyclicBlockMatrix (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    (hU : ∀ i k, algebraMap O A (standardChainDiag π a i k) • U i k = C i *ᵥ U (finRotate r i) k)
    (i : Fin r) (k : Fin h) :
    standardChainColumn (cyclicBlockMatrix C) s (fun k p ↦ U p.1 k p.2) i k = U i k := by
  induction i using Fin.finRotate_induction (s k) with
  | self =>
    ext x
    rw [standardChainColumn_apply_self]
  | step i hik ih =>
    have h1 := hU i k
    rw [standardChainDiag_of_notMem π (mt (hs i k).1 hik), map_one, one_smul, ← ih,
      ← cyclicBlockMatrix_block C i] at h1
    ext x
    rw [h1, mulVec_standardChainColumn (cyclicBlockMatrix_mem_weightSubmodule C),
      Grid.card_cIco_finRotate_add_one hik, standardChainColumn]

/-- The composite of the matrices `C i` once around the chain, from the index `i` to itself,
multiplies the `k`th column at `i` by `π`. -/
private theorem cyclicBlockMatrix_pow_mulVec (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    (hU : ∀ i k, algebraMap O A (standardChainDiag π a i k) • U i k = C i *ᵥ U (finRotate r i) k)
    (i : Fin r) (k : Fin h) (x : Fin q) :
    (cyclicBlockMatrix C ^ r *ᵥ cyclicBlockMatrix C ^ (Grid.cIco i (s k)).card *ᵥ
      fun p ↦ U p.1 k p.2) (i, x) = algebraMap O A π * U i k x := by
  have key := standardChainColumn_cyclicBlockMatrix π hs hU
  -- once around the chain from the index `s k` to itself
  have h1 (x : Fin q) : (cyclicBlockMatrix C ^ r *ᵥ fun p ↦ U p.1 k p.2) (s k, x) =
      algebraMap O A π * U (s k) k x := by
    have h2 := congr_fun (hU (s k) k) x
    rw [standardChainDiag_of_mem π ((hs _ _).2 rfl), ← key (finRotate r _),
      ← cyclicBlockMatrix_block C (s k),
      mulVec_standardChainColumn (cyclicBlockMatrix_mem_weightSubmodule C),
      Grid.card_cIco_finRotate_self_add_one] at h2
    exact h2.symm
  rw [mulVec_mulVec, pow_mul_comm, ← mulVec_mulVec, ← key i k, standardChainColumn,
    ← smul_eq_mul, ← Pi.smul_apply, ← mulVec_smul]
  refine mulVec_congr_of_mem_weightSubmodule
    (pow_mem_weightSubmodule_natCast (cyclicBlockMatrix_mem_weightSubmodule C) _) fun ⟨j, z⟩ hj ↦ ?_
  obtain rfl : j = s k := ZMod.natCast_fin_val_injective <| by
    simp only [cyclicBlockDegree_apply] at hj
    beta_reduce
    rw [← Grid.natCast_add_card_cIco i (s k), ← hj]
    ring
  exact h1 z

/-- If columns that satisfy the equations of the chain with the matrices `C` span at every index,
then the composite of the `C i` around the chain is multiplication by `π`. -/
theorem cyclicBlockMatrix_pow_eq_smul_one_of_span_eq_top
    (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    (hU : ∀ i k, algebraMap O A (standardChainDiag π a i k) • U i k = C i *ᵥ U (finRotate r i) k)
    (hspan : ∀ i, Submodule.span A (Set.range (U i)) = ⊤) :
    cyclicBlockMatrix C ^ r = algebraMap O A π • 1 := by
  refine ext_of_mulVec_single fun p ↦ funext fun ⟨i, x⟩ ↦ ?_
  generalize (Pi.single p 1 : Fin r × Fin q → A) = v
  -- the `i`th component of `v` is a combination of the columns at `i`
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1
    (hspan i ▸ Submodule.mem_top : (fun x ↦ v (i, x)) ∈ Submodule.span A (Set.range (U i)))
  let w := ∑ k, c k • cyclicBlockMatrix C ^ (Grid.cIco i (s k)).card *ᵥ fun p ↦ U p.1 k p.2
  have hv (z : Fin q) : v (i, z) = w (i, z) := by
    have hw : w (i, z) = ∑ k, (c k • cyclicBlockMatrix C ^ (Grid.cIco i (s k)).card *ᵥ
        fun p ↦ U p.1 k p.2) (i, z) := Finset.sum_apply _ _ _
    rw [← congr_fun hc z, hw, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, ← standardChainColumn_cyclicBlockMatrix π hs hU i k,
        standardChainColumn]
  have hvw : (cyclicBlockMatrix C ^ r *ᵥ v) (i, x) = (cyclicBlockMatrix C ^ r *ᵥ w) (i, x) := by
    refine mulVec_congr_of_mem_weightSubmodule
      (pow_mem_weightSubmodule_natCast (cyclicBlockMatrix_mem_weightSubmodule C) r)
      fun ⟨j, z⟩ hj ↦ ?_
    obtain rfl : i = j := ZMod.natCast_fin_val_injective <| by
      simp only [ZMod.natCast_self, sub_eq_zero, cyclicBlockDegree_apply, neg_inj] at hj
      exact hj
    exact hv z
  rw [hvw, smul_mulVec, one_mulVec, Pi.smul_apply, ← congr_fun hc x, mulVec_sum]
  simp only [Finset.sum_apply, mulVec_smul, Pi.smul_apply, cyclicBlockMatrix_pow_mulVec π hs hU,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ mul_left_comm _ _ _

end Column

/-! ### The charts -/

section Main

variable {O : Type u} [CommRing O] (K : Type u) [CommRing K] [Algebra O K] (π : O)
  {a : Fin r → Fin h}

/-- A homomorphism `ψ` from a `K`-algebra `P` to a local ring factors through a local homomorphism
from a localization `B` of `P`. If `P` is flat over `K` or reduced, then so is `B`. -/
private theorem exists_factorization_isLocalHom {P A : Type u} [CommRing P] [Algebra K P]
    [CommRing A] [IsLocalRing A] [Algebra K A] (ψ : P →ₐ[K] A) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsLocalRing B) (_ : Algebra K B) (g : P →ₐ[K] B)
      (f : B →ₐ[K] A), IsLocalHom (f : B →+* A) ∧ f.comp g = ψ ∧
        (Module.Flat K P → Module.Flat K B) ∧ (_root_.IsReduced P → _root_.IsReduced B) := by
  let 𝔭 := (IsLocalRing.maximalIdeal A).comap (ψ : P →+* A)
  have hψ (x : 𝔭.primeCompl) : IsUnit (ψ x) := IsLocalRing.notMem_maximalIdeal.1 x.property
  refine ⟨Localization.AtPrime 𝔭, _, inferInstance, _, IsScalarTower.toAlgHom K P _,
    IsLocalization.liftAlgHom (M := 𝔭.primeCompl) (f := ψ) hψ,
    IsLocalization.AtPrime.isLocalHom_lift 𝔭 hψ le_rfl,
    AlgHom.ext fun x ↦ IsLocalization.lift_eq _ _, fun _ ↦ .trans K P _, fun _ ↦ inferInstance⟩

/-- Columns over a local `K`-algebra `A` that satisfy the equations of the chain are the images of
such columns over the localization `B` of a polynomial ring over the coordinate ring of the cyclic
families of `q × q` matrices with composite `π`. -/
private theorem exists_chart_columns (ha : StrictMono a) {A : Type u} [CommRing A] [IsLocalRing A]
    [Algebra O A] [Algebra K A] [IsScalarTower O K A] {U : Fin r → Fin h → Fin q → A}
    (hU : ∀ i, Submodule.span A (Set.range (U i)) = ⊤)
    (hc : ∀ i, ∃ C : Matrix (Fin q) (Fin q) A, ∀ k,
      algebraMap O A (standardChainDiag π a i k) • U i k = C *ᵥ U (finRotate r i) k) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra O B) (_ : Algebra K B) (_ : IsScalarTower O K B)
      (f : B →ₐ[K] A) (V : Fin r → Fin h → Fin q → B),
        (Module.Flat K (CyclicCoordinateRing K r (Fin q) (algebraMap O K π)) → Module.Flat K B) ∧
        (_root_.IsReduced (CyclicCoordinateRing K r (Fin q) (algebraMap O K π)) →
          _root_.IsReduced B) ∧
        (∀ i, Submodule.span B (Set.range (V i)) = ⊤) ∧
        (∀ i, ∃ C : Matrix (Fin q) (Fin q) B, ∀ k,
          algebraMap O B (standardChainDiag π a i k) • V i k = C *ᵥ V (finRotate r i) k) ∧
        ∀ i k, f ∘ V i k = U i k := by
  let R := CyclicCoordinateRing K r (Fin q) (algebraMap O K π)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- for the empty chain there is no condition
    let : Algebra O R := ((algebraMap K R).comp (algebraMap O K)).toAlgebra
    exact ⟨R, _, _, _, .of_algebraMap_eq' rfl, CyclicCoordinateRing.lift nofun
      (Subsingleton.elim _ _), nofun, id, id, nofun, nofun, nofun⟩
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨s, hs⟩ := exists_forall_mem_standardChainStep_iff_eq ha
  choose C hC using hc
  -- the given columns define a point `ψ` of the polynomial ring `P`: the cyclic family of matrices
  -- `C`, and the vectors `y k` that the powers of the matrix with these blocks move to the columns
  let P := MvPolynomial (Fin h × Fin r × Fin q) R
  let φ : R →ₐ[K] A := CyclicCoordinateRing.lift C <| by
    rw [← IsScalarTower.algebraMap_apply]
    exact cyclicBlockMatrix_pow_eq_smul_one_of_span_eq_top π hs hC hU
  let ψ : P →ₐ[K] A := MvPolynomial.aevalTower φ fun p ↦ U p.2.1 p.1 p.2.2
  obtain ⟨B, _, _, _, g, f, _, hfg, hflat, hred⟩ := exists_factorization_isLocalHom K ψ
  let : Algebra O B := ((algebraMap K B).comp (algebraMap O K)).toAlgebra
  have : IsScalarTower O K B := .of_algebraMap_eq' rfl
  let ι : R →ₐ[K] B := g.comp (IsScalarTower.toAlgHom K R P)
  -- the columns over `B` given by the universal family and the variables
  let D (i : Fin r) := (CyclicCoordinateRing.universal K r (Fin q) (algebraMap O K π) i).map
    (ι : R →+* B)
  let V : Fin r → Fin h → Fin q → B :=
    standardChainColumn (cyclicBlockMatrix D) s fun k p ↦ g (.X (k, p))
  have hD : cyclicBlockMatrix D ^ r = algebraMap O B π • 1 := by
    rw [IsScalarTower.algebraMap_apply O K B, ← ι.commutes]
    exact cyclicBlockMatrix_map_pow_eq_smul_one
      (CyclicCoordinateRing.cyclicBlockMatrix_universal_pow _ _ _ _) _
  have hV (i k) : f ∘ V i k = U i k := by
    have hfD (i) : (D i).map (f : B →+* A) = C i := ext fun x y ↦
      (DFunLike.congr_fun hfg _).trans <|
        (MvPolynomial.aevalTower_C _ _ _).trans (CyclicCoordinateRing.lift_universal _ _ _ _ _)
    have hy (k) : ((f : B →+* A) ∘ fun p ↦ g (.X (k, p))) = fun p ↦ U p.1 k p.2 :=
      funext fun p ↦ (DFunLike.congr_fun hfg _).trans (MvPolynomial.aevalTower_X _ _ _)
    rw [← standardChainColumn_cyclicBlockMatrix π hs hC i k]
    refine (comp_standardChainColumn (f : B →+* A) _ s _ i k).trans ?_
    simp only [map_cyclicBlockMatrix D _ (map_zero _), hfD, hy]
  refine ⟨B, _, _, _, inferInstance, f, V, fun (_ : Module.Flat K R) ↦ hflat (.trans K R P),
    fun (_ : _root_.IsReduced R) ↦ hred inferInstance, fun i ↦ ?_,
    fun i ↦ ⟨_, standardChainDiag_smul_standardChainColumn π hs
      (cyclicBlockMatrix_mem_weightSubmodule D) hD _ i⟩, hV⟩
  rw [← (f : B →+* A).span_range_comp_eq_top_iff_of_isLocalHom, ← hU i]
  exact congrArg (fun W ↦ Submodule.span A (Set.range W)) (funext (hV i))

/-- Every point of the incidence scheme over a local `K`-algebra factors through a `K`-algebra `B`
that is flat over `K`, respectively reduced, if the coordinate ring of the cyclic families of
`q × q` matrices with composite `π` is. -/
private theorem exists_factorization (ha : StrictMono a) {A : CommRingCat.{u}} [IsLocalRing A]
    (φ : .of K ⟶ A) (g : Spec A ⟶ (standardChainScheme O π q a).left)
    (hg : g ≫ (standardChainScheme O π q a).hom =
      Spec.map φ ≫ Spec.map (CommRingCat.ofHom (algebraMap O K))) :
    ∃ (B : CommRingCat.{u}) (ψ : .of K ⟶ B) (p : Spec B ⟶ (standardChainScheme O π q a).left)
      (f : B ⟶ A),
        (Module.Flat K (CyclicCoordinateRing K r (Fin q) (algebraMap O K π)) → ψ.hom.Flat) ∧
        (_root_.IsReduced (CyclicCoordinateRing K r (Fin q) (algebraMap O K π)) →
          _root_.IsReduced B) ∧
        p ≫ (standardChainScheme O π q a).hom =
          Spec.map ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap O K)) ∧
        ψ ≫ f = φ ∧ Spec.map f ≫ p = g := by
  let : Algebra K A := φ.hom.toAlgebra
  let : Algebra O A := (φ.hom.comp (algebraMap O K)).toAlgebra
  have : IsScalarTower O K A := .of_algebraMap_eq' rfl
  obtain ⟨U, hU, hc, hUg⟩ := exists_standardChainSchemeHomOfColumns_eq π (A := A)
    (Over.homMk (V := standardChainScheme O π q a) g (by
      simp only [hg, Over.mk_hom, CommRingCat.ofHom_comp, Spec.map_comp,
        RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]))
  obtain ⟨B, _, _, _, _, f, V, hflat, hred, hV, hVc, hfV⟩ := exists_chart_columns K π ha hU hc
  refine ⟨.of B, CommRingCat.ofHom (algebraMap K B),
    (standardChainSchemeHomOfColumns π V hV hVc).left, CommRingCat.ofHom f,
    fun h ↦ RingHom.flat_algebraMap_iff.2 (hflat h), hred, ?_,
    CommRingCat.hom_ext f.comp_algebraMap, ?_⟩
  · simp only [Over.w, Over.mk_hom, IsScalarTower.algebraMap_eq O K B, CommRingCat.ofHom_comp,
      Spec.map_comp]
  · exact (SpecMap_comp_standardChainSchemeHomOfColumns_left π (f.restrictScalars O)
      fun i k x ↦ congr_fun (hfV i k) x).trans (congrArg Over.Hom.left hUg)

/-- **Flatness of the incidence scheme from cyclic families of matrices.** The incidence scheme of a
strictly increasing standard periodic lattice chain with `r` members, in quotient rank `q`, is flat
over the base as soon as the coordinate ring of the families of `r` square matrices of size `q` with
cyclic composites `π` is.

The chain has to be strictly increasing. For `h = 2`, `q = 1` and the constant family `a` on two
indices, both transitions are multiplication by `π`; over a discrete valuation ring with uniformizer
`π` the generic fibre is then the diagonal `ℙ¹` and the special fibre is `ℙ¹ × ℙ¹`. -/
theorem flat_standardChainScheme_hom_of_flat (ha : StrictMono a)
    [hR : Module.Flat O (CyclicCoordinateRing O r (Fin q) π)] :
    Flat (standardChainScheme O π q a).hom := by
  refine .of_forall_exists_fromSpecStalk_lift _ fun x ↦ ?_
  obtain ⟨φ, hφ⟩ := Spec.map_surjective
    ((standardChainScheme O π q a).left.fromSpecStalk x ≫ (standardChainScheme O π q a).hom)
  obtain ⟨B, ψ, p, f, hψ, -, hp, -, hf⟩ := exists_factorization O π ha φ _
    (hφ.symm.trans (by rw [Spec.map_algebraMap_self, Category.comp_id]))
  refine ⟨_, p, _, hf, ?_⟩
  rw [hp, Spec.map_algebraMap_self, Category.comp_id]
  exact Flat.SpecMap_iff.2 (hψ hR)

/-- **Reducedness of the incidence scheme from cyclic families of matrices.** The base change to `K`
of the incidence scheme of a strictly increasing chain is reduced as soon as the coordinate ring
over `K` of the families of `r` square matrices of size `q` with cyclic composites `π` is. -/
theorem isReduced_pullback_standardChainScheme_hom (ha : StrictMono a)
    [hR : _root_.IsReduced (CyclicCoordinateRing K r (Fin q) (algebraMap O K π))] :
    IsReduced (pullback (standardChainScheme O π q a).hom
      (Spec.map (CommRingCat.ofHom (algebraMap O K)))) := by
  refine isReduced_of_forall_exists_fromSpecStalk_lift fun x ↦ ?_
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (Scheme.fromSpecStalk _ x ≫ pullback.snd _ _)
  obtain ⟨B, ψ, p, f, -, hB, hp, hψ, hf⟩ := exists_factorization K π ha φ
    (Scheme.fromSpecStalk _ x ≫ pullback.fst _ _)
    (by rw [hφ, Category.assoc, Category.assoc, pullback.condition])
  have := hB hR
  refine ⟨_, pullback.lift p (Spec.map ψ) hp, Spec.map f, pullback.hom_ext ?_ ?_, inferInstance⟩
  · rw [Category.assoc, pullback.lift_fst, hf]
  · rw [Category.assoc, pullback.lift_snd, ← hφ, ← Spec.map_comp, hψ]

/-- The geometric fibres of the incidence scheme of a strictly increasing chain are reduced if the
coordinate rings over fields of the families of `r` square matrices of size `q` with cyclic
composites `π` are. -/
theorem geometricallyReduced_standardChainScheme_hom (ha : StrictMono a)
    (hR : ∀ (k : Type u) [Field k] [Algebra O k],
      _root_.IsReduced (CyclicCoordinateRing k r (Fin q) (algebraMap O k π))) :
    GeometricallyReduced (standardChainScheme O π q a).hom :=
  (geometricallyReduced_iff _).2 <|
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun k _ _ ↦
      have := hR k
      isReduced_pullback_standardChainScheme_hom k π ha

/-- The incidence scheme of a strictly increasing chain is reduced if the coordinate ring of the
families of `r` square matrices of size `q` with cyclic composites `π` is. -/
theorem isReduced_standardChainScheme_left (ha : StrictMono a)
    [_root_.IsReduced (CyclicCoordinateRing O r (Fin q) π)] :
    IsReduced (standardChainScheme O π q a).left := by
  have := isReduced_pullback_standardChainScheme_hom O π ha (q := q)
  exact isReduced_of_isOpenImmersion (inv (pullback.fst (standardChainScheme O π q a).hom
    (Spec.map (CommRingCat.ofHom (algebraMap O O)))))

/-! ### The schematic closure of the generic fibre -/

/-- If the incidence scheme is flat, its base change to an algebra `K` containing `O` is
schematically dense in it. For a domain `O` with fraction field `K`, this is the generic fibre. -/
theorem isSchemeTheoreticallyDominant_pullback_fst_standardChainScheme
    [Flat (standardChainScheme O π q a).hom] (hK : Function.Injective (algebraMap O K)) :
    IsSchemeTheoreticallyDominant (pullback.fst (standardChainScheme O π q a).hom
      (Spec.map (CommRingCat.ofHom (algebraMap O K)))) := by
  have := (isSchemeTheoreticallyDominant_SpecMap_iff (CommRingCat.ofHom (algebraMap O K))).2 hK
  infer_instance

/-- **The incidence scheme is the schematic closure of its generic fibre** if it is flat: the ideal
sheaf of the schematic image of the generic fibre in the product of the Grassmannians is the ideal
sheaf `TauCeti.AlgebraicGeometry.transitionIncidence` of the incidence scheme. -/
theorem ker_pullback_fst_comp_transitionSchemeι_standardChainTransition
    [Flat (standardChainScheme O π q a).hom] (hK : Function.Injective (algebraMap O K)) :
    (pullback.fst (standardChainScheme O π q a).hom
        (Spec.map (CommRingCat.ofHom (algebraMap O K))) ≫
      (transitionSchemeι O (Fin h → O) (fun _ ↦ q) (finRotate r) id
        (standardChainTransition O π a)).left).ker =
      transitionIncidence O (Fin h → O) (fun _ ↦ q) (finRotate r) id
        (standardChainTransition O π a) := by
  have := isSchemeTheoreticallyDominant_pullback_fst_standardChainScheme K π (a := a) (q := q) hK
  rw [Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant, ker_transitionSchemeι]

end Main

end TauCeti.AlgebraicGeometry
