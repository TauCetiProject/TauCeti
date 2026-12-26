/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
public import TauCeti.LinearAlgebra.Matrix.WeightSupport.Cyclic.CoordinateRing.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.LocalProperties.Reduced
import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Columns
import TauCeti.AlgebraicGeometry.Morphisms.LocalLift
import TauCeti.RingTheory.LocalRing.Localization
import TauCeti.RingTheory.LocalRing.RingHom.Span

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

For the empty chain, `r = 0`, there is no condition, and the coordinate ring is `O`. Let `r ≥ 1`.
Over a local `O`-algebra `A`, every `F_i` is the kernel of a map `A^h → A^q` with columns
`U_i(k)`, and compatibility with the `i`th transition says that `D_i(k) U_i(k) = C_i U_{i+1}(k)` for
a square matrix `C_i`, where `D_i(k)` is `π` if `i` is the unique step `s(k)` that rescales the
basis vector `e_k`, and `1` otherwise. As the `D_i` multiply to `π` and the columns span, each
composite of the `C_i` once around the cycle is `π`. Away from `s(k)` the equations determine the
`k`th columns from that at `s(k)`: `U_i(k) = C_i C_{i+1} ⋯ C_{s(k)-1} y_k` with `y_k = U_{s(k)}(k)`.
Conversely, any matrices `C_i` with composites `π` and any vectors `y_k` give columns satisfying the
equations. These are the columns `TauCeti.AlgebraicGeometry.standardChainColumn` of
`TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Columns`.

So every point over `A` comes from a localization of a polynomial ring over
`Matrix.CyclicCoordinateRing O r (Fin q) π`. These localizations do not give open subschemes of the
incidence scheme, since changing the bases of the quotients changes the `C_i` and `y_k` but not the
point. But every morphism from the spectrum of a local ring to the incidence scheme lifts to one of
them, and that is enough to descend flatness and reducedness.

## Main results

* `TauCeti.AlgebraicGeometry.flat_standardChainScheme_hom_of_flat`: the incidence scheme is flat if
  the coordinate ring of the cyclic families of matrices is.
* `TauCeti.AlgebraicGeometry.isReduced_pullback_standardChainScheme_hom_of_isReduced`,
  `TauCeti.AlgebraicGeometry.geometricallyReduced_standardChainScheme_hom_of_isReduced`,
  `TauCeti.AlgebraicGeometry.isReduced_standardChainScheme_left_of_isReduced`: the same for
  reducedness of its base changes, of its geometric fibres and of the scheme itself.

## References

* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*, Math. Ann. 321
  (2001), §4, for the incidence scheme, its local equations and the flatness theorem in every rank.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct Matrix

namespace TauCeti.AlgebraicGeometry

variable {h r q : ℕ}

/-! ### The charts -/

section Main

variable {O : Type u} [CommRing O] (K : Type u) [CommRing K] [Algebra O K] (π : O)
  {a : Fin r → Fin h}

/-- Let `f : B → A` be a homomorphism to a local ring that reflects units, and let `U` be columns
over `A` that span and satisfy the equations of the chain with the matrices `C`. If the `C i` lift
to matrices `D i` over `B` with composite `π`, and the entries of the columns lift to vectors `y k`,
then `U` lifts to columns over `B` that span and satisfy the equations of the chain. -/
private theorem exists_columns_comp_eq {s : Fin h → Fin r}
    (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k) {A B : Type u} [CommRing A] [IsLocalRing A]
    [CommRing B] [Algebra O A] [Algebra O B] (f : B →+* A) [IsLocalHom f]
    {U : Fin r → Fin h → Fin q → A} (hU : ∀ i, Submodule.span A (Set.range (U i)) = ⊤)
    {C : Fin r → Matrix (Fin q) (Fin q) A}
    (hC : ∀ i k, algebraMap O A (standardChainDiag π a i k) • U i k = C i *ᵥ U (finRotate r i) k)
    {D : Fin r → Matrix (Fin q) (Fin q) B} (hD : cyclicBlockMatrix D ^ r = algebraMap O B π • 1)
    (hfD : ∀ i, (D i).map f = C i) {y : Fin h → Fin r × Fin q → B}
    (hy : ∀ k, f ∘ y k = fun p ↦ U p.1 k p.2) :
    ∃ V : Fin r → Fin h → Fin q → B, (∀ i, Submodule.span B (Set.range (V i)) = ⊤) ∧
      (∀ i, ∃ C : Matrix (Fin q) (Fin q) B, ∀ k,
        algebraMap O B (standardChainDiag π a i k) • V i k = C *ᵥ V (finRotate r i) k) ∧
      ∀ i k, f ∘ V i k = U i k := by
  have hV (i k) : f ∘ standardChainColumn (cyclicBlockMatrix D) s y i k = U i k := by
    rw [comp_standardChainColumn, cyclicBlockMatrix_map D _ (map_zero _), funext hfD, funext hy,
      standardChainColumn_cyclicBlockMatrix π hs hC]
  refine ⟨standardChainColumn (cyclicBlockMatrix D) s y, fun i ↦ ?_, fun i ↦ ⟨_,
    standardChainDiag_smul_standardChainColumn π hs (cyclicBlockMatrix_mem_weightSubmodule D) hD
      y i⟩, hV⟩
  rw [← f.span_range_comp_eq_top_iff_of_isLocalHom, funext (hV i), hU i]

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
  -- it factors through a local homomorphism from the localization `B` of `P` at a prime
  let 𝔭 := (IsLocalRing.maximalIdeal A).comap (ψ : P →+* A)
  have hψ (x : 𝔭.primeCompl) : IsUnit (ψ x) := IsLocalRing.notMem_maximalIdeal.1 x.property
  let B := Localization.AtPrime 𝔭
  let f : B →ₐ[K] A := IsLocalization.liftAlgHom (M := 𝔭.primeCompl) (f := ψ) hψ
  have : IsLocalHom (f : B →+* A) := IsLocalization.AtPrime.isLocalHom_lift 𝔭 hψ le_rfl
  have hfg (x : P) : f (algebraMap P B x) = ψ x := by simp [f]
  let : Algebra O B := ((algebraMap K B).comp (algebraMap O K)).toAlgebra
  have : IsScalarTower O K B := .of_algebraMap_eq' rfl
  let ι : R →ₐ[K] B := (IsScalarTower.toAlgHom K P B).comp (IsScalarTower.toAlgHom K R P)
  -- the universal family and the variables lift the matrices and the columns to `B`
  let D (i : Fin r) := (CyclicCoordinateRing.universal K r (Fin q) (algebraMap O K π) i).map
    (ι : R →+* B)
  have hD : cyclicBlockMatrix D ^ r = algebraMap O B π • 1 := by
    rw [IsScalarTower.algebraMap_apply O K B, ← ι.commutes]
    exact cyclicBlockMatrix_map_pow_eq_smul_one
      (CyclicCoordinateRing.cyclicBlockMatrix_universal_pow _ _ _ _) _
  have hfD (i : Fin r) : (D i).map (f : B →+* A) = C i := by
    have hψR (x : R) : ψ (algebraMap R P x) = φ x := MvPolynomial.aevalTower_algebraMap _ _ _
    ext x y
    simp only [D, ι, Matrix.map_apply, RingHom.coe_coe, AlgHom.comp_apply,
      IsScalarTower.coe_toAlgHom', hfg, hψR]
    exact CyclicCoordinateRing.lift_universal _ _ _ _ _
  have hfX (k : Fin h) : (f : B →+* A) ∘ (fun p ↦ algebraMap P B (.X (k, p))) =
      fun p ↦ U p.1 k p.2 := by
    have hψX (p : Fin r × Fin q) : ψ (.X (k, p)) = U p.1 k p.2 := MvPolynomial.aevalTower_X _ _ _
    ext p
    simp only [Function.comp_apply, RingHom.coe_coe, hfg, hψX]
  obtain ⟨V, hV⟩ := exists_columns_comp_eq π hs (f : B →+* A) hU hC hD hfD hfX
  exact ⟨B, _, _, _, inferInstance, f, V, fun (_ : Module.Flat K R) ↦
      have : Module.Flat K P := .trans K R P
      .trans K P B,
    fun (_ : _root_.IsReduced R) ↦ inferInstance, hV⟩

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
theorem isReduced_pullback_standardChainScheme_hom_of_isReduced (ha : StrictMono a)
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
theorem geometricallyReduced_standardChainScheme_hom_of_isReduced (ha : StrictMono a)
    (hR : ∀ (k : Type u) [Field k] [Algebra O k],
      _root_.IsReduced (CyclicCoordinateRing k r (Fin q) (algebraMap O k π))) :
    GeometricallyReduced (standardChainScheme O π q a).hom :=
  (geometricallyReduced_iff _).2 <|
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun k _ _ ↦
      have := hR k
      isReduced_pullback_standardChainScheme_hom_of_isReduced k π ha

/-- The incidence scheme of a strictly increasing chain is reduced if the coordinate ring of the
families of `r` square matrices of size `q` with cyclic composites `π` is. -/
theorem isReduced_standardChainScheme_left_of_isReduced (ha : StrictMono a)
    [_root_.IsReduced (CyclicCoordinateRing O r (Fin q) π)] :
    IsReduced (standardChainScheme O π q a).left := by
  have := isReduced_pullback_standardChainScheme_hom_of_isReduced O π ha (q := q)
  exact isReduced_of_isOpenImmersion (inv (pullback.fst (standardChainScheme O π q a).hom
    (Spec.map (CommRingCat.ofHom (algebraMap O O)))))

end Main

end TauCeti.AlgebraicGeometry
