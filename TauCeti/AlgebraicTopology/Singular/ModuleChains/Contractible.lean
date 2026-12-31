/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.SingleHomology
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Acyclicity of the singular chains of a contractible space

The singular homology of a contractible space vanishes in positive degrees, and the reduced
homology of a path-connected space vanishes in degree zero.  For chains with coefficients in a
ring, this file states these facts on elements: a cycle of positive degree is a boundary, and a
`0`-chain of augmentation zero is a boundary.  It also states them for the whole complex: the
augmented singular chain complex of a contractible space is exact, that is, the augmentation onto
the coefficient ring in degree `0` is a quasi-isomorphism (a `QuasiIso` instance). Conversely, a
path-connected space whose chains have no homology in positive degrees has the homology of a point:
the map to a point induces isomorphisms on singular homology
(`TauCeti.isIso_singularHomologyMap_isTerminalPUnit_from_of_subsingleton`).

For a contractible target, this filling property extends homotopies of singular chain maps
while retaining prescribed components on a face-closed family. The difference of two
homotopies with common endpoints admits a degree-two filling with prescribed values on
a subcomplex. This is the relative simplex filling used for subdivision prisms in Sella,
Comparison of sheaf cohomology and singular cohomology, Proposition 2.1,
https://arxiv.org/abs/1602.06674.

## Main results

* `TauCeti.singularChains_exists_d_eq_of_d_eq_zero`: positive-degree cycles of a contractible
  space are boundaries.
* `TauCeti.singularChains_exists_d_eq_of_augment_eq_zero`: `0`-chains of augmentation zero of a
  path-connected space are boundaries.
* `TauCeti.quasiIso_singularChainsAugmentation`: the augmented singular chain complex of a
  contractible space is exact.
* `TauCeti.exists_singularChains_homotopy_relative_of_contractible` extends prescribed
  homotopy values on a face-closed family.
* `TauCeti.exists_singularChains_secondHomotopy_restricting` extends a prescribed
  degree-two filling on a subcomplex.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial

universe u

namespace TauCeti

variable {k : Type u} [Ring k]

/-- The positive-degree cycles of the simplicial singular chains of a contractible space are
boundaries. -/
theorem singularChains_exists_d_eq_of_d_eq_zero (X : TopCat.{u}) [ContractibleSpace X] (q : ℕ)
    (z : ((singularChains k).obj X).X (q + 1))
    (hz : ((singularChains k).obj X).d (q + 1) q z = 0) :
    ∃ b, ((singularChains k).obj X).d (q + 2) (q + 1) b = z := by
  have hzero := isZero_singularHomologyFunctor_of_contractibleSpace (C := ModuleCat.{u} k)
    (ModuleCat.of k k) X (n := q + 1) (Nat.succ_ne_zero q)
  have hexact : ((singularChains k).obj X).ExactAt (q + 1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hzero
  rw [HomologicalComplex.exactAt_iff' _ (q + 2) (q + 1) q (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hexact
  exact hexact z hz

/-- In a connected simplicial set, the map from `0`-chains to the coproduct over the path
components followed by the codiagonal is the augmentation, and the codiagonal is injective. -/
private theorem singularAugment_eq_zero {X : TopCat.{u}} [PathConnectedSpace X]
    {z : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k k)).X 0}
    (hz : singularAugment k X z = 0) :
    SSet.π₀.fromChainComplexXZero (TopCat.toSSet.obj X) (ModuleCat.of k k) z = 0 := by
  let D : (∐ fun _ : (TopCat.toSSet.obj X).π₀ ↦ ModuleCat.of k k) ⟶ ModuleCat.of k k :=
    Sigma.desc fun _ ↦ 𝟙 _
  have hD : SSet.π₀.fromChainComplexXZero (TopCat.toSSet.obj X) (ModuleCat.of k k) ≫ D =
      ModuleCat.ofHom (singularAugment k X) := by
    refine SSet.chainComplex_hom_ext fun σ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    simp only [SSet.π₀.comp_fromChainComplexXZero_assoc, Sigma.ι_comp_desc, D]
    exact (singularAugment_simplexChain X σ 1).symm
  obtain ⟨c⟩ : Nonempty (TopCat.toSSet.obj X).π₀ := inferInstance
  let ιc : ModuleCat.of k k ⟶ ∐ fun _ : (TopCat.toSSet.obj X).π₀ ↦ ModuleCat.of k k :=
    Sigma.ι (fun _ : (TopCat.toSSet.obj X).π₀ ↦ ModuleCat.of k k) c
  have hsec : D ≫ ιc = 𝟙 _ := by
    refine Sigma.hom_ext _ _ fun c' ↦ ?_
    obtain rfl : c = c' := Subsingleton.elim _ _
    simp [D, ιc]
  set w := SSet.π₀.fromChainComplexXZero (TopCat.toSSet.obj X) (ModuleCat.of k k) z
  have h1 : D w = 0 := by
    have := congrArg (fun g ↦ g.hom z) hD
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
    exact this.trans hz
  calc w = (D ≫ ιc) w := by rw [hsec]; rfl
    _ = 0 := by rw [ModuleCat.comp_apply, h1, map_zero]

/-- A `0`-chain of augmentation zero of the simplicial singular chains of a path-connected space
is a boundary. -/
theorem singularChains_exists_d_eq_of_augment_eq_zero (X : TopCat.{u}) [PathConnectedSpace X]
    (z : ((singularChains k).obj X).X 0) (hz : singularAugment k X z = 0) :
    ∃ b, ((singularChains k).obj X).d 1 0 b = z := by
  have hexact := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ (SSet.π₀.d_fromChainComplexXZero (TopCat.toSSet.obj X)
      (ModuleCat.of k k) 1))
    (SSet.isColimitCokernelCoforkChainComplexDOneZero _ _)
  rw [ShortComplex.moduleCat_exact_iff] at hexact
  exact hexact z (singularAugment_eq_zero hz)

variable (k) in
/-- **The augmented singular chain complex of a contractible space is exact**: the augmentation
is a quasi-isomorphism onto the coefficient ring in degree `0`. -/
instance quasiIso_singularChainsAugmentation (X : TopCat.{u}) [ContractibleSpace X] :
    QuasiIso (singularChainsAugmentation k X) where
  quasiIsoAt m := by
    cases m with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,
        ShortComplex.quasiIso_iff_of_zeros' _ (by simp) rfl rfl]
      have hε : ((singularChains k).obj X).d 1 0 ≫ ModuleCat.ofHom (singularAugment k X) = 0 := by
        ext x
        exact singularAugment_d X x
      have hex : (ShortComplex.mk _ _ hε).Exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        exact fun z hz ↦ singularChains_exists_d_eq_of_augment_eq_zero X z hz
      obtain ⟨x⟩ := (inferInstance : Nonempty X)
      refine ⟨(ShortComplex.exact_iff_of_iso ?_).1 hex, ?_⟩
      · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 _).symm (by simp)
          (by
            simp only [HomologicalComplex.shortComplexFunctor'_map_τ₂, Iso.refl_hom,
              singularChainsAugmentation_f_zero, ChainComplex.single₀ObjXSelf]
            exact (Category.comp_id _).symm)
      · rw [HomologicalComplex.shortComplexFunctor'_map_τ₂, singularChainsAugmentation_f_zero]
        -- In degree `0` the single complex is `k` by definition, so an element of it is a scalar.
        exact (ModuleCat.epi_iff_surjective _).2 fun (a : k) ↦
          ⟨simplexChain (TopCat.toSSetObj₀Equiv.symm x) a, singularAugment_simplexChain X _ a⟩
    | succ m =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..)]
      exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
        (isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of k k) X
          (Nat.succ_ne_zero m))

variable (k) in
/-- In a positive degree, the map from `Y` to a point induces an isomorphism on singular homology
with coefficients in `k` exactly when the homology of `Y` vanishes in that degree. -/
theorem isIso_singularHomologyMap_isTerminalPUnit_from_succ_iff (Y : TopCat.{u}) (i : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} k) (i + 1)).obj (ModuleCat.of k k)).map
        (TopCat.isTerminalPUnit.from Y)) ↔
      Subsingleton (((singularChains k).obj Y).homology (i + 1)) := by
  have hpt := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} k) (i + 1)
    (ModuleCat.of k k) (TopCat.of PUnit.{u + 1}) i.succ_ne_zero
  refine ⟨fun _ ↦ ?_, fun h ↦ (ModuleCat.isZero_iff_subsingleton.2 h).isIso hpt _⟩
  exact (subsingleton_singularChains_homology_iff_of_isIso k (TopCat.isTerminalPUnit.from Y)
    (i + 1)).2 (ModuleCat.isZero_iff_subsingleton.1 hpt)

variable (k) in
/-- **A path-connected space without positive-degree homology has the homology of a point**: with
coefficients in `k`, the map to a point induces isomorphisms on singular homology in every degree.
In degree zero both augmentations are isomorphisms. -/
theorem isIso_singularHomologyMap_isTerminalPUnit_from_of_subsingleton (Y : TopCat.{u})
    [PathConnectedSpace Y] (hY : ∀ i, Subsingleton (((singularChains k).obj Y).homology (i + 1)))
    (q : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).map
      (TopCat.isTerminalPUnit.from Y)) := by
  rcases q with _ | i
  · exact isIso_singularHomologyMap_zero_of_pathConnectedSpace _ _
  · exact (isIso_singularHomologyMap_isTerminalPUnit_from_succ_iff k Y i).2 (hY i)

open Opposite

variable {X Y : TopCat.{u}}

/-- Lift a map out of singular chains through a linear map on its values,
retaining prescribed lifts on a selected family of simplices. -/
theorem exists_singularChains_linearMap_lift_on_simplices (n m : ℕ)
    (d : ((singularChains k).obj Y).X (m + 1) →ₗ[k] ((singularChains k).obj Y).X m)
    (z : ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X m)
    (hz : ∀ c, ∃ b, d b = z c)
    (S : Set ((TopCat.toSSet.obj X) _⦋n⦌))
    (p : ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (m + 1))
    (hp : ∀ σ ∈ S, d (p (simplexChain σ 1)) = z (simplexChain σ 1)) :
    ∃ h : ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (m + 1),
      (∀ σ ∈ S, h (simplexChain σ 1) = p (simplexChain σ 1)) ∧ ∀ c, d (h c) = z c := by
  classical
  choose b hb using fun σ : (TopCat.toSSet.obj X) _⦋n⦌ ↦ hz (simplexChain σ 1)
  let q := fun σ ↦ if σ ∈ S then p (simplexChain σ 1) else b σ
  refine ⟨chainsDesc q, fun σ hσ ↦ ?_, ?_⟩
  · rw [chainsDesc_simplexChain_one]
    exact ite_eq_left hσ
  · have he : d.comp (chainsDesc q) = z := by
      apply singularChains_linearMap_ext
      intro σ
      rw [LinearMap.comp_apply, chainsDesc_simplexChain_one]
      by_cases hσ : σ ∈ S
      · exact (congrArg _ (ite_eq_left hσ)).trans (hp σ hσ)
      · exact (congrArg _ (ite_eq_right hσ)).trans (hb σ)
    exact fun c ↦ DFunLike.congr_fun he c

/-- Assemble successive choices satisfying a relation between adjacent degrees. The
induction data are a pair of adjacent components, since the next extension can depend
on both. -/
private theorem exists_adjacent_components {A : ℕ → Type*} (G : ∀ n, A n → Prop)
    (L : ∀ n, A n → A (n + 1) → Prop)
    (a : A 0) (b : A 1) (ha : G 0 a) (hb : G 1 b) (hab : L 0 a b)
    (next : ∀ n x y, G n x → G (n + 1) y → L n x y →
      ∃ z, G (n + 2) z ∧ L (n + 1) y z) :
    ∃ f : ∀ n, A n, f 0 = a ∧ (∀ n, G n (f n)) ∧ ∀ n, L n (f n) (f (n + 1)) := by
  let D (n : ℕ) := {t : A n × A (n + 1) // G n t.1 ∧ G (n + 1) t.2 ∧ L n t.1 t.2}
  let base : D 0 := ⟨(a, b), ha, hb, hab⟩
  let step (n : ℕ) (r : D n) : D (n + 1) := by
    have h := next n r.val.1 r.val.2 r.property.1 r.property.2.1 r.property.2.2
    exact ⟨(r.val.2, Classical.choose h), r.property.2.1, (Classical.choose_spec h).1,
      (Classical.choose_spec h).2⟩
  let seq : ∀ n, D n := fun n ↦ Nat.rec base (fun n r ↦ step n r) n
  exact ⟨fun n ↦ (seq n).val.1, rfl, fun n ↦ (seq n).property.1, fun n ↦
    (seq n).property.2.2⟩

/-- Agreement on the faces of a simplex implies agreement on its boundary. -/
theorem singularChains_linearMap_d_eq_of_faces {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]
    (h p : ((singularChains k).obj X).X n →ₗ[k] V)
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌)
    (he : ∀ i : Fin (n + 2),
      h (simplexChain ((TopCat.toSSet.obj X).δ i σ) 1) =
        p (simplexChain ((TopCat.toSSet.obj X).δ i σ) 1)) :
    h (((singularChains k).obj X).d (n + 1) n (simplexChain σ 1)) =
      p (((singularChains k).obj X).d (n + 1) n (simplexChain σ 1)) := by
  rw [singularChains_d_simplexChain, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, map_zsmul, he i]

/-- A degree-one cycle of maps into the chains of a contractible space has a
degree-two filling. Prescribed fillings on a face-closed family can be retained.
Applied to the difference of two homotopies, this gives a homotopy between them.
The construction uses the simplex-by-simplex filling of Sella, Comparison of
sheaf cohomology and singular cohomology, Proposition 2.1,
https://arxiv.org/abs/1602.06674. -/
theorem exists_singularChains_secondHomotopy_relative [ContractibleSpace Y]
    (Q : ∀ n, ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (n + 1))
    (hQ₀ : ∀ c, ((singularChains k).obj Y).d 1 0 (Q 0 c) = 0)
    (hQ : ∀ n c, ((singularChains k).obj Y).d (n + 2) (n + 1) (Q (n + 1) c) +
      Q n (((singularChains k).obj X).d (n + 1) n c) = 0)
    (S : ∀ n, Set ((TopCat.toSSet.obj X) _⦋n⦌))
    (hS : ∀ n σ, σ ∈ S (n + 1) → ∀ i : Fin (n + 2), (TopCat.toSSet.obj X).δ i σ ∈ S n)
    (p : ∀ n, ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (n + 2))
    (hp₀ : ∀ σ ∈ S 0, ((singularChains k).obj Y).d 2 1 (p 0 (simplexChain σ 1)) =
      Q 0 (simplexChain σ 1))
    (hp : ∀ n σ, σ ∈ S (n + 1) →
      ((singularChains k).obj Y).d (n + 3) (n + 2) (p (n + 1) (simplexChain σ 1)) =
        Q (n + 1) (simplexChain σ 1) +
          p n (((singularChains k).obj X).d (n + 1) n (simplexChain σ 1))) :
    ∃ J : ∀ n, ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (n + 2),
      (∀ n σ, σ ∈ S n → J n (simplexChain σ 1) = p n (simplexChain σ 1)) ∧
      (∀ c, ((singularChains k).obj Y).d 2 1 (J 0 c) = Q 0 c) ∧
      ∀ n c, ((singularChains k).obj Y).d (n + 3) (n + 2) (J (n + 1) c) =
        Q (n + 1) c + J n (((singularChains k).obj X).d (n + 1) n c) := by
  classical
  let A (n : ℕ) := ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (n + 2)
  let G (n : ℕ) (j : A n) := ∀ σ ∈ S n, j (simplexChain σ 1) = p n (simplexChain σ 1)
  let L (n : ℕ) (j : A n) (j' : A (n + 1)) := ∀ c,
    ((singularChains k).obj Y).d (n + 3) (n + 2) (j' c) =
      Q (n + 1) c + j (((singularChains k).obj X).d (n + 1) n c)
  have next (n : ℕ) (j : A n)
      (hj : ∀ c : ((singularChains k).obj X).X (n + 1),
        ((singularChains k).obj Y).d (n + 2) (n + 1)
          (j (((singularChains k).obj X).d (n + 1) n c)) =
            Q n (((singularChains k).obj X).d (n + 1) n c))
      (hg : G n j) :
      ∃ j' : A (n + 1), G (n + 1) j' ∧ L n j j' := by
    let z := Q (n + 1) + j.comp (((singularChains k).obj X).d (n + 1) n).hom
    have hz (c : ((singularChains k).obj X).X (n + 1)) :
        ∃ b, ((singularChains k).obj Y).d (n + 3) (n + 2) b = z c := by
      apply singularChains_exists_d_eq_of_d_eq_zero Y (n + 1)
      change ((singularChains k).obj Y).d (n + 2) (n + 1)
        (Q (n + 1) c + j (((singularChains k).obj X).d (n + 1) n c)) = 0
      rw [map_add, hj]
      exact hQ n c
    obtain ⟨j', hg', hl'⟩ := exists_singularChains_linearMap_lift_on_simplices
      (n + 1) (n + 2) (((singularChains k).obj Y).d (n + 3) (n + 2)).hom z hz
      (S (n + 1)) (p (n + 1)) (by
        intro σ hσ
        change ((singularChains k).obj Y).d (n + 3) (n + 2)
          (p (n + 1) (simplexChain σ 1)) =
            Q (n + 1) (simplexChain σ 1) +
              j (((singularChains k).obj X).d (n + 1) n (simplexChain σ 1))
        rw [singularChains_linearMap_d_eq_of_faces j (p n) σ (fun i ↦ hg _ (hS n σ hσ i))]
        exact hp n σ hσ)
    exact ⟨j', hg', hl'⟩
  obtain ⟨j₀, hg₀, hl₀⟩ := exists_singularChains_linearMap_lift_on_simplices
    0 1 (((singularChains k).obj Y).d 2 1).hom (Q 0)
    (fun c ↦ singularChains_exists_d_eq_of_d_eq_zero Y 0 _ (hQ₀ c)) (S 0) (p 0) hp₀
  have hj₀ : ∀ c : ((singularChains k).obj X).X 1,
      ((singularChains k).obj Y).d 2 1 (j₀ (((singularChains k).obj X).d 1 0 c)) =
        Q 0 (((singularChains k).obj X).d 1 0 c) := fun c ↦ hl₀ _
  obtain ⟨j₁, hg₁, hl₁⟩ := next 0 j₀ hj₀ hg₀
  obtain ⟨J, h0, hg, hl⟩ := exists_adjacent_components G L j₀ j₁ hg₀ hg₁ hl₁
    (fun n _ y _ hy hxy ↦ next (n + 1) y (by
      intro c
      rw [hxy, HomologicalComplex.d_comp_d_apply, map_zero, add_zero]) hy)
  exact ⟨J, hg, h0 ▸ hl₀, hl⟩

/-- Two homotopies between the same singular chain maps admit a second
homotopy into a contractible target, relative to prescribed values on a
face-closed family. The homotopies are given by their degreewise components. -/
theorem exists_singularChains_homotopy_between_homotopies_relative [ContractibleSpace Y]
    (f g : (singularChains k).obj X ⟶ (singularChains k).obj Y)
    (H K : ∀ n, ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (n + 1))
    (hH₀ : ∀ c, ((singularChains k).obj Y).d 1 0 (H 0 c) = f.f 0 c - g.f 0 c)
    (hK₀ : ∀ c, ((singularChains k).obj Y).d 1 0 (K 0 c) = f.f 0 c - g.f 0 c)
    (hH : ∀ n c, ((singularChains k).obj Y).d (n + 2) (n + 1) (H (n + 1) c) +
      H n (((singularChains k).obj X).d (n + 1) n c) = f.f (n + 1) c - g.f (n + 1) c)
    (hK : ∀ n c, ((singularChains k).obj Y).d (n + 2) (n + 1) (K (n + 1) c) +
      K n (((singularChains k).obj X).d (n + 1) n c) = f.f (n + 1) c - g.f (n + 1) c)
    (S : ∀ n, Set ((TopCat.toSSet.obj X) _⦋n⦌))
    (hS : ∀ n σ, σ ∈ S (n + 1) → ∀ i : Fin (n + 2), (TopCat.toSSet.obj X).δ i σ ∈ S n)
    (p : ∀ n, ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (n + 2))
    (hp₀ : ∀ σ ∈ S 0, ((singularChains k).obj Y).d 2 1 (p 0 (simplexChain σ 1)) =
      H 0 (simplexChain σ 1) - K 0 (simplexChain σ 1))
    (hp : ∀ n σ, σ ∈ S (n + 1) →
      ((singularChains k).obj Y).d (n + 3) (n + 2) (p (n + 1) (simplexChain σ 1)) =
        H (n + 1) (simplexChain σ 1) - K (n + 1) (simplexChain σ 1) +
          p n (((singularChains k).obj X).d (n + 1) n (simplexChain σ 1))) :
    ∃ J : ∀ n, ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (n + 2),
      (∀ n σ, σ ∈ S n → J n (simplexChain σ 1) = p n (simplexChain σ 1)) ∧
      (∀ c, ((singularChains k).obj Y).d 2 1 (J 0 c) = H 0 c - K 0 c) ∧
      ∀ n c, ((singularChains k).obj Y).d (n + 3) (n + 2) (J (n + 1) c) =
        H (n + 1) c - K (n + 1) c + J n (((singularChains k).obj X).d (n + 1) n c) := by
  let Q := fun n ↦ H n - K n
  have hQ₀ (c : ((singularChains k).obj X).X 0) :
      ((singularChains k).obj Y).d 1 0 (Q 0 c) = 0 := by
    change ((singularChains k).obj Y).d 1 0 (H 0 c - K 0 c) = 0
    rw [map_sub, hH₀, hK₀, sub_self]
  have hQ (n : ℕ) (c : ((singularChains k).obj X).X (n + 1)) :
      ((singularChains k).obj Y).d (n + 2) (n + 1) (Q (n + 1) c) +
        Q n (((singularChains k).obj X).d (n + 1) n c) = 0 := by
    change ((singularChains k).obj Y).d (n + 2) (n + 1) (H (n + 1) c - K (n + 1) c) +
      (H n (((singularChains k).obj X).d (n + 1) n c) -
        K n (((singularChains k).obj X).d (n + 1) n c)) = 0
    rw [map_sub]
    calc
      _ = (((singularChains k).obj Y).d (n + 2) (n + 1) (H (n + 1) c) +
          H n (((singularChains k).obj X).d (n + 1) n c)) -
        (((singularChains k).obj Y).d (n + 2) (n + 1) (K (n + 1) c) +
          K n (((singularChains k).obj X).d (n + 1) n c)) := by abel
      _ = 0 := by rw [hH, hK, sub_self]
  exact exists_singularChains_secondHomotopy_relative Q hQ₀ hQ S hS p hp₀ hp

/-- The next homotopy value on a chain of degree at least two can be obtained by
filling the difference of its two images, corrected by the homotopy on its boundary.
This is the extension step in Sella, Comparison of sheaf cohomology and singular
cohomology, Proposition 2.1, https://arxiv.org/abs/1602.06674. -/
theorem exists_homotopy_value_of_boundary [ContractibleSpace Y]
    (f g : (singularChains k).obj X ⟶ (singularChains k).obj Y)
    (n : ℕ)
    (h : ((singularChains k).obj X).X (n + 1) →ₗ[k] ((singularChains k).obj Y).X (n + 2))
    (h' : ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (n + 1))
    (hh : ∀ z, ((singularChains k).obj Y).d (n + 2) (n + 1) (h z) +
      h' (((singularChains k).obj X).d (n + 1) n z) = f.f (n + 1) z - g.f (n + 1) z)
    (c : ((singularChains k).obj X).X (n + 2)) :
    ∃ b, ((singularChains k).obj Y).d (n + 3) (n + 2) b =
      f.f (n + 2) c - g.f (n + 2) c - h (((singularChains k).obj X).d (n + 2) (n + 1) c) := by
  apply singularChains_exists_d_eq_of_d_eq_zero Y (n + 1)
  have hc := hh (((singularChains k).obj X).d (n + 2) (n + 1) c)
  rw [HomologicalComplex.d_comp_d_apply, map_zero, add_zero] at hc
  rw [map_sub, map_sub, f.comm_apply, g.comm_apply, hc, sub_self]

/-- The degree-one correction only needs the degree-zero homotopy law, since the
differential out of degree zero is zero. -/
theorem exists_homotopy_value_degree_one [ContractibleSpace Y]
    (f g : (singularChains k).obj X ⟶ (singularChains k).obj Y)
    (h : ((singularChains k).obj X).X 0 →ₗ[k] ((singularChains k).obj Y).X 1)
    (hh : ∀ z, ((singularChains k).obj Y).d 1 0 (h z) = f.f 0 z - g.f 0 z)
    (c : ((singularChains k).obj X).X 1) :
    ∃ b, ((singularChains k).obj Y).d 2 1 b =
      f.f 1 c - g.f 1 c - h (((singularChains k).obj X).d 1 0 c) := by
  apply singularChains_exists_d_eq_of_d_eq_zero Y 0
  rw [map_sub, map_sub, f.comm_apply, g.comm_apply, hh, sub_self]

/-- Extend a partial homotopy while retaining prescribed values on a family of
simplices. The prescribed values satisfy the boundary law using the prescribed
homotopy on faces. This permits compatible choices on a subcomplex. -/
theorem exists_homotopy_extension_relative [ContractibleSpace Y] (n : ℕ)
    (f g : (singularChains k).obj X ⟶ (singularChains k).obj Y)
    (h : ((singularChains k).obj X).X (n + 1) →ₗ[k] ((singularChains k).obj Y).X (n + 2))
    (h' : ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (n + 1))
    (hh : ∀ z, ((singularChains k).obj Y).d (n + 2) (n + 1) (h z) +
      h' (((singularChains k).obj X).d (n + 1) n z) = f.f (n + 1) z - g.f (n + 1) z)
    (S : Set ((TopCat.toSSet.obj X) _⦋n + 2⦌))
    (p : ((singularChains k).obj X).X (n + 2) →ₗ[k] ((singularChains k).obj Y).X (n + 3))
    (hp : ∀ σ ∈ S, ((singularChains k).obj Y).d (n + 3) (n + 2) (p (simplexChain σ 1)) +
      h (((singularChains k).obj X).d (n + 2) (n + 1) (simplexChain σ 1)) =
        f.f (n + 2) (simplexChain σ 1) - g.f (n + 2) (simplexChain σ 1)) :
    ∃ h'' : ((singularChains k).obj X).X (n + 2) →ₗ[k] ((singularChains k).obj Y).X (n + 3),
      (∀ σ ∈ S, h'' (simplexChain σ 1) = p (simplexChain σ 1)) ∧
      ∀ z, ((singularChains k).obj Y).d (n + 3) (n + 2) (h'' z) =
        f.f (n + 2) z - g.f (n + 2) z - h (((singularChains k).obj X).d (n + 2) (n + 1) z) := by
  let z := (f.f (n + 2)).hom - (g.f (n + 2)).hom -
    h.comp (((singularChains k).obj X).d (n + 2) (n + 1)).hom
  have hz (c : ((singularChains k).obj X).X (n + 2)) :
      ∃ b, ((singularChains k).obj Y).d (n + 3) (n + 2) b = z c :=
    exists_homotopy_value_of_boundary f g n h h' hh c
  have hp' (σ) (hσ : σ ∈ S) :
      ((singularChains k).obj Y).d (n + 3) (n + 2) (p (simplexChain σ 1)) =
        z (simplexChain σ 1) :=
    eq_sub_of_add_eq (hp σ hσ)
  obtain ⟨h'', he, hd⟩ := exists_singularChains_linearMap_lift_on_simplices
    (n + 2) (n + 2) (((singularChains k).obj Y).d (n + 3) (n + 2)).hom z hz S p hp'
  exact ⟨h'', he, hd⟩

/-- Extend a homotopy with prescribed values on selected simplices when the
previous homotopy agrees with the prescription on their faces. -/
theorem exists_homotopy_extension_relative_on_faces [ContractibleSpace Y] (n : ℕ)
    (f g : (singularChains k).obj X ⟶ (singularChains k).obj Y)
    (h : ((singularChains k).obj X).X (n + 1) →ₗ[k] ((singularChains k).obj Y).X (n + 2))
    (h' : ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (n + 1))
    (hh : ∀ z, ((singularChains k).obj Y).d (n + 2) (n + 1) (h z) +
      h' (((singularChains k).obj X).d (n + 1) n z) = f.f (n + 1) z - g.f (n + 1) z)
    (S : Set ((TopCat.toSSet.obj X) _⦋n + 2⦌))
    (p : ((singularChains k).obj X).X (n + 1) →ₗ[k] ((singularChains k).obj Y).X (n + 2))
    (q : ((singularChains k).obj X).X (n + 2) →ₗ[k] ((singularChains k).obj Y).X (n + 3))
    (hf : ∀ σ ∈ S, ∀ i : Fin (n + 3),
      h (simplexChain ((TopCat.toSSet.obj X).δ i σ) 1) =
        p (simplexChain ((TopCat.toSSet.obj X).δ i σ) 1))
    (hq : ∀ σ ∈ S, ((singularChains k).obj Y).d (n + 3) (n + 2) (q (simplexChain σ 1)) +
      p (((singularChains k).obj X).d (n + 2) (n + 1) (simplexChain σ 1)) =
        f.f (n + 2) (simplexChain σ 1) - g.f (n + 2) (simplexChain σ 1)) :
    ∃ h'' : ((singularChains k).obj X).X (n + 2) →ₗ[k] ((singularChains k).obj Y).X (n + 3),
      (∀ σ ∈ S, h'' (simplexChain σ 1) = q (simplexChain σ 1)) ∧
      ∀ z, ((singularChains k).obj Y).d (n + 3) (n + 2) (h'' z) =
        f.f (n + 2) z - g.f (n + 2) z - h (((singularChains k).obj X).d (n + 2) (n + 1) z) := by
  apply exists_homotopy_extension_relative n f g h h' hh S q
  intro σ hσ
  rw [singularChains_linearMap_d_eq_of_faces h p σ (hf σ hσ)]
  exact hq σ hσ

/-- A homotopy prescribed on a face-closed family of simplices extends to
all singular chains when the target is contractible. The degreewise maps
agree with the prescription on the family and satisfy the homotopy law.
The construction follows Sella, Comparison of sheaf cohomology and singular
cohomology, Proposition 2.1, https://arxiv.org/abs/1602.06674. -/
theorem exists_singularChains_homotopy_relative [ContractibleSpace Y]
    (f g : (singularChains k).obj X ⟶ (singularChains k).obj Y)
    (hfg : ∀ c, singularAugment k Y (f.f 0 c) = singularAugment k Y (g.f 0 c))
    (S : ∀ n, Set ((TopCat.toSSet.obj X) _⦋n⦌))
    (hS : ∀ n σ, σ ∈ S (n + 1) → ∀ i : Fin (n + 2), (TopCat.toSSet.obj X).δ i σ ∈ S n)
    (p : ∀ n, ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (n + 1))
    (hp₀ : ∀ σ ∈ S 0, ((singularChains k).obj Y).d 1 0 (p 0 (simplexChain σ 1)) =
      f.f 0 (simplexChain σ 1) - g.f 0 (simplexChain σ 1))
    (hp : ∀ n σ, σ ∈ S (n + 1) →
      ((singularChains k).obj Y).d (n + 2) (n + 1) (p (n + 1) (simplexChain σ 1)) +
        p n (((singularChains k).obj X).d (n + 1) n (simplexChain σ 1)) =
        f.f (n + 1) (simplexChain σ 1) - g.f (n + 1) (simplexChain σ 1)) :
    ∃ H : ∀ n, ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (n + 1),
      (∀ n σ, σ ∈ S n → H n (simplexChain σ 1) = p n (simplexChain σ 1)) ∧
      (∀ c, ((singularChains k).obj Y).d 1 0 (H 0 c) = f.f 0 c - g.f 0 c) ∧
      ∀ n c, ((singularChains k).obj Y).d (n + 2) (n + 1) (H (n + 1) c) +
        H n (((singularChains k).obj X).d (n + 1) n c) =
        f.f (n + 1) c - g.f (n + 1) c := by
  classical
  let A (n : ℕ) := ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (n + 1)
  let G (n : ℕ) (a : A n) := ∀ σ ∈ S n, a (simplexChain σ 1) = p n (simplexChain σ 1)
  let L (n : ℕ) (a : A n) (b : A (n + 1)) := ∀ c,
    ((singularChains k).obj Y).d (n + 2) (n + 1) (b c) +
      a (((singularChains k).obj X).d (n + 1) n c) = f.f (n + 1) c - g.f (n + 1) c
  have hz₀ (c : ((singularChains k).obj X).X 0) :
      ∃ b, ((singularChains k).obj Y).d 1 0 b = ((f.f 0).hom - (g.f 0).hom) c := by
    apply singularChains_exists_d_eq_of_augment_eq_zero Y
    rw [LinearMap.sub_apply, map_sub, hfg, sub_self]
  obtain ⟨h₀, hh₀, hd₀⟩ := exists_singularChains_linearMap_lift_on_simplices
    0 0 (((singularChains k).obj Y).d 1 0).hom
    ((f.f 0).hom - (g.f 0).hom) hz₀ (S 0) (p 0) hp₀
  have hd₀' (c : ((singularChains k).obj X).X 0) :
      ((singularChains k).obj Y).d 1 0 (h₀ c) = f.f 0 c - g.f 0 c := hd₀ c
  let z₁ := (f.f 1).hom - (g.f 1).hom - h₀.comp (((singularChains k).obj X).d 1 0).hom
  have hz₁ (c : ((singularChains k).obj X).X 1) :
      ∃ b, ((singularChains k).obj Y).d 2 1 b = z₁ c :=
    exists_homotopy_value_degree_one f g h₀ hd₀' c
  obtain ⟨h₁, hh₁, hd₁⟩ := exists_singularChains_linearMap_lift_on_simplices
    1 1 (((singularChains k).obj Y).d 2 1).hom z₁ hz₁ (S 1) (p 1) (by
      intro σ hσ
      have he := singularChains_linearMap_d_eq_of_faces h₀ (p 0) σ
        (fun i ↦ hh₀ _ (hS 0 σ hσ i))
      have h := hp 0 σ hσ
      rw [← he] at h
      exact eq_sub_of_add_eq h)
  have hl₀ : L 0 h₀ h₁ := by
    intro c
    rw [hd₁]
    dsimp [z₁]
    abel
  obtain ⟨H, h0, hg, hl⟩ := exists_adjacent_components G L h₀ h₁ hh₀ hh₁ hl₀ (by
    intro n x y _ hy hxy
    have hf (σ) (hσ : σ ∈ S (n + 2)) (i : Fin (n + 3)) :
        y (simplexChain ((TopCat.toSSet.obj X).δ i σ) 1) =
          p (n + 1) (simplexChain ((TopCat.toSSet.obj X).δ i σ) 1) :=
      hy _ (hS (n + 1) σ hσ i)
    obtain ⟨z, hz, he⟩ := exists_homotopy_extension_relative_on_faces n f g y x
      hxy (S (n + 2)) (p (n + 1)) (p (n + 2)) hf (hp (n + 1))
    refine ⟨z, hz, fun c ↦ ?_⟩
    rw [he]
    abel)
  exact ⟨H, hg, h0 ▸ hd₀', hl⟩

/-- Assemble degreewise linear homotopy data into a homotopy of chain maps. -/
def singularChainsHomotopyOfLinearMaps
    (f g : (singularChains k).obj X ⟶ (singularChains k).obj Y)
    (H : ∀ n, ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (n + 1))
    (h₀ : ∀ c, ((singularChains k).obj Y).d 1 0 (H 0 c) = f.f 0 c - g.f 0 c)
    (hs : ∀ n c, ((singularChains k).obj Y).d (n + 2) (n + 1) (H (n + 1) c) +
      H n (((singularChains k).obj X).d (n + 1) n c) = f.f (n + 1) c - g.f (n + 1) c) :
    Homotopy f g where
  hom i j := if h : i + 1 = j then ModuleCat.ofHom (H i) ≫
    eqToHom (congrArg (fun n ↦ ((singularChains k).obj Y).X n) h) else 0
  zero i j hij := dite_eq_right hij
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex,
        prevD_eq _ (ComplexShape.down_mk 1 0 rfl), zero_add]
      simp only [dite_eq_left rfl, eqToHom_refl]
      apply ModuleCat.hom_ext
      ext c
      change f.f 0 c = ((singularChains k).obj Y).d 1 0 (H 0 c) + g.f 0 c
      rw [h₀]
      abel
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex,
        prevD_eq _ (ComplexShape.down_mk (n + 2) (n + 1) rfl)]
      simp only [dite_eq_left rfl, eqToHom_refl]
      apply ModuleCat.hom_ext
      ext c
      change f.f (n + 1) c = H n (((singularChains k).obj X).d (n + 1) n c) +
        ((singularChains k).obj Y).d (n + 2) (n + 1) (H (n + 1) c) + g.f (n + 1) c
      have hh : H n (((singularChains k).obj X).d (n + 1) n c) +
          ((singularChains k).obj Y).d (n + 2) (n + 1) (H (n + 1) c) =
          f.f (n + 1) c - g.f (n + 1) c := (add_comm _ _).trans (hs n c)
      calc
        _ = (f.f (n + 1) c - g.f (n + 1) c) + g.f (n + 1) c := by abel
        _ = _ := by rw [← hh]

/-- Relative homotopy of singular chain maps, with its prescribed components on
a face-closed family of simplices. -/
theorem exists_singularChains_homotopy_relative_of_contractible [ContractibleSpace Y]
    (f g : (singularChains k).obj X ⟶ (singularChains k).obj Y)
    (hfg : ∀ c, singularAugment k Y (f.f 0 c) = singularAugment k Y (g.f 0 c))
    (S : ∀ n, Set ((TopCat.toSSet.obj X) _⦋n⦌))
    (hS : ∀ n σ, σ ∈ S (n + 1) → ∀ i : Fin (n + 2), (TopCat.toSSet.obj X).δ i σ ∈ S n)
    (p : ∀ n, ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (n + 1))
    (hp₀ : ∀ σ ∈ S 0, ((singularChains k).obj Y).d 1 0 (p 0 (simplexChain σ 1)) =
      f.f 0 (simplexChain σ 1) - g.f 0 (simplexChain σ 1))
    (hp : ∀ n σ, σ ∈ S (n + 1) →
      ((singularChains k).obj Y).d (n + 2) (n + 1) (p (n + 1) (simplexChain σ 1)) +
        p n (((singularChains k).obj X).d (n + 1) n (simplexChain σ 1)) =
        f.f (n + 1) (simplexChain σ 1) - g.f (n + 1) (simplexChain σ 1)) :
    ∃ t : Homotopy f g, ∀ n σ, σ ∈ S n →
      (t.hom n (n + 1)).hom (simplexChain σ 1) = p n (simplexChain σ 1) := by
  obtain ⟨H, hH, h₀, hs⟩ := exists_singularChains_homotopy_relative f g hfg S hS p hp₀ hp
  refine ⟨singularChainsHomotopyOfLinearMaps f g H h₀ hs, ?_⟩
  intro n σ hσ
  simp only [singularChainsHomotopyOfLinearMaps, dite_eq_left rfl, eqToHom_refl]
  change H n (simplexChain σ 1) = p n (simplexChain σ 1)
  exact hH n σ hσ

section

variable {A B : ChainComplex (ModuleCat.{u} k) ℕ} {f g : A ⟶ B}

/-- The degree-zero and successor equations for the components of a homotopy
of nonnegative chain complexes of modules. -/
theorem homotopy_chainComplex_component_equations (h : Homotopy f g) :
    (∀ c, B.d 1 0 (h.hom 0 1 c) = f.f 0 c - g.f 0 c) ∧
      ∀ n c, B.d (n + 2) (n + 1) (h.hom (n + 1) (n + 2) c) +
        h.hom n (n + 1) (A.d (n + 1) n c) = f.f (n + 1) c - g.f (n + 1) c := by
  constructor
  · intro c
    have he := h.comm 0
    rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add] at he
    have he' := congrArg (fun l : A.X 0 ⟶ B.X 0 ↦ l c) he
    change f.f 0 c = B.d 1 0 (h.hom 0 1 c) + g.f 0 c at he'
    exact eq_sub_of_add_eq he'.symm
  · intro n c
    have he := h.comm (n + 1)
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at he
    have he' := congrArg (fun l : A.X (n + 1) ⟶ B.X (n + 1) ↦ l c) he
    change f.f (n + 1) c = h.hom n (n + 1) (A.d (n + 1) n c) +
      B.d (n + 2) (n + 1) (h.hom (n + 1) (n + 2) c) + g.f (n + 1) c at he'
    apply eq_sub_of_add_eq
    calc
      _ = h.hom n (n + 1) (A.d (n + 1) n c) +
          B.d (n + 2) (n + 1) (h.hom (n + 1) (n + 2) c) + g.f (n + 1) c := by abel
      _ = _ := he'.symm

end

/-- A pair of Mathlib homotopies on singular chains has a relative second
homotopy when the target is contractible. The prescribed components on the
face-closed family are retained. -/
theorem exists_singularChains_secondHomotopy_of_homotopies_relative [ContractibleSpace Y]
    {f g : (singularChains k).obj X ⟶ (singularChains k).obj Y}
    (H K : Homotopy f g)
    (S : ∀ n, Set ((TopCat.toSSet.obj X) _⦋n⦌))
    (hS : ∀ n σ, σ ∈ S (n + 1) → ∀ i : Fin (n + 2), (TopCat.toSSet.obj X).δ i σ ∈ S n)
    (p : ∀ n, ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (n + 2))
    (hp₀ : ∀ σ ∈ S 0, ((singularChains k).obj Y).d 2 1 (p 0 (simplexChain σ 1)) =
      H.hom 0 1 (simplexChain σ 1) - K.hom 0 1 (simplexChain σ 1))
    (hp : ∀ n σ, σ ∈ S (n + 1) →
      ((singularChains k).obj Y).d (n + 3) (n + 2) (p (n + 1) (simplexChain σ 1)) =
        H.hom (n + 1) (n + 2) (simplexChain σ 1) - K.hom (n + 1) (n + 2) (simplexChain σ 1) +
          p n (((singularChains k).obj X).d (n + 1) n (simplexChain σ 1))) :
    ∃ J : ∀ n, ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (n + 2),
      (∀ n σ, σ ∈ S n → J n (simplexChain σ 1) = p n (simplexChain σ 1)) ∧
      (∀ c, ((singularChains k).obj Y).d 2 1 (J 0 c) =
        H.hom 0 1 c - K.hom 0 1 c) ∧
      ∀ n c, ((singularChains k).obj Y).d (n + 3) (n + 2) (J (n + 1) c) =
        H.hom (n + 1) (n + 2) c - K.hom (n + 1) (n + 2) c +
          J n (((singularChains k).obj X).d (n + 1) n c) := by
  obtain ⟨hH₀, hH⟩ := homotopy_chainComplex_component_equations H
  obtain ⟨hK₀, hK⟩ := homotopy_chainComplex_component_equations K
  exact exists_singularChains_homotopy_between_homotopies_relative f g
    (fun n ↦ (H.hom n (n + 1)).hom) (fun n ↦ (K.hom n (n + 1)).hom)
    hH₀ hK₀ hH hK S hS p hp₀ hp

/-- Agreement on the simplices of a subcomplex gives agreement on its chains
after inclusion into the singular chains of the ambient space. -/
theorem singularChains_restrict_linearMap_ext
    (S : (TopCat.toSSet.obj X).Subcomplex) (n : ℕ) (V : ModuleCat.{u} k)
    (f : ((singularChains k).obj X).X n →ₗ[k] V)
    (g : ((S : SSet).chainComplex (ModuleCat.of k k)).X n →ₗ[k] V)
    (h : ∀ σ : (S : SSet) _⦋n⦌, f (simplexChain (S.ι.app _ σ) 1) =
      g ((S : SSet).ιChainComplex (R := ModuleCat.of k k) σ 1)) :
    ∀ c, f ((SSet.chainComplexMap S.ι (ModuleCat.of k k)).f n c) = g c := by
  have he : (SSet.chainComplexMap S.ι (ModuleCat.of k k)).f n ≫ ModuleCat.ofHom f =
      ModuleCat.ofHom g := by
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc, SSet.ι_chainComplexMap_f]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact h σ
  exact fun c ↦ congrArg
    (fun l : ((S : SSet).chainComplex (ModuleCat.of k k)).X n ⟶ V ↦ l c) he

/-- A linear map on the chains of a subcomplex extends to the ambient
singular chains. Its values on simplices outside the subcomplex can be zero. -/
theorem exists_singularChains_linearMap_extension_subcomplex
    (S : (TopCat.toSSet.obj X).Subcomplex) (n : ℕ) (V : ModuleCat.{u} k)
    (g : ((S : SSet).chainComplex (ModuleCat.of k k)).X n →ₗ[k] V) :
    ∃ f : ((singularChains k).obj X).X n →ₗ[k] V,
      ∀ c, f ((SSet.chainComplexMap S.ι (ModuleCat.of k k)).f n c) = g c := by
  classical
  let q (σ : (TopCat.toSSet.obj X) _⦋n⦌) : V :=
    if h : σ ∈ S.obj (op ⦋n⦌) then
      g ((S : SSet).ιChainComplex (R := ModuleCat.of k k) ⟨σ, h⟩ 1)
    else 0
  refine ⟨chainsDesc q, singularChains_restrict_linearMap_ext S n V (chainsDesc q) g ?_⟩
  intro σ
  rw [chainsDesc_simplexChain_one]
  change (if h : σ.val ∈ S.obj (op ⦋n⦌) then
    g ((S : SSet).ιChainComplex (R := ModuleCat.of k k) ⟨σ.val, h⟩ 1) else 0) = _
  rw [dite_eq_left σ.property]
  rfl

/-- Extend a prescribed second homotopy on a subcomplex to the ambient
singular chains. The resulting second homotopy restricts to the given one
on all chains of the subcomplex. The boundary equations for the prescription
are evaluated using the inclusion of the subcomplex. -/
theorem exists_singularChains_secondHomotopy_restricting [ContractibleSpace Y]
    {f g : (singularChains k).obj X ⟶ (singularChains k).obj Y}
    (H K : Homotopy f g) (S : (TopCat.toSSet.obj X).Subcomplex)
    (j : ∀ n, ((S : SSet).chainComplex (ModuleCat.of k k)).X n →ₗ[k]
      ((singularChains k).obj Y).X (n + 2))
    (hj₀ : ∀ c, ((singularChains k).obj Y).d 2 1 (j 0 c) =
      H.hom 0 1 ((SSet.chainComplexMap S.ι (ModuleCat.of k k)).f 0 c) -
        K.hom 0 1 ((SSet.chainComplexMap S.ι (ModuleCat.of k k)).f 0 c))
    (hj : ∀ n c, ((singularChains k).obj Y).d (n + 3) (n + 2) (j (n + 1) c) =
      H.hom (n + 1) (n + 2) ((SSet.chainComplexMap S.ι (ModuleCat.of k k)).f (n + 1) c) -
        K.hom (n + 1) (n + 2) ((SSet.chainComplexMap S.ι (ModuleCat.of k k)).f (n + 1) c) +
        j n (((S : SSet).chainComplex (ModuleCat.of k k)).d (n + 1) n c)) :
    ∃ J : ∀ n, ((singularChains k).obj X).X n →ₗ[k] ((singularChains k).obj Y).X (n + 2),
      (∀ n c, J n ((SSet.chainComplexMap S.ι (ModuleCat.of k k)).f n c) = j n c) ∧
      (∀ c, ((singularChains k).obj Y).d 2 1 (J 0 c) =
        H.hom 0 1 c - K.hom 0 1 c) ∧
      ∀ n c, ((singularChains k).obj Y).d (n + 3) (n + 2) (J (n + 1) c) =
        H.hom (n + 1) (n + 2) c - K.hom (n + 1) (n + 2) c +
          J n (((singularChains k).obj X).d (n + 1) n c) := by
  classical
  choose p hp using fun n ↦ exists_singularChains_linearMap_extension_subcomplex
    S n (((singularChains k).obj Y).X (n + 2)) (j n)
  let I := SSet.chainComplexMap S.ι (ModuleCat.of k k)
  have hi (n : ℕ) (σ : (S : SSet) _⦋n⦌) :
      (I.f n) ((S : SSet).ιChainComplex (R := ModuleCat.of k k) σ 1) =
        simplexChain (S.ι.app _ σ) 1 := by
    rw [← ModuleCat.comp_apply, SSet.ι_chainComplexMap_f]
  have hg (n : ℕ) (σ : (S : SSet) _⦋n⦌) :
      p n (simplexChain (S.ι.app _ σ) 1) =
        j n ((S : SSet).ιChainComplex (R := ModuleCat.of k k) σ 1) :=
    (congrArg (p n) (hi n σ)).symm.trans (hp n _)
  have hd (n : ℕ) (c : ((S : SSet).chainComplex (ModuleCat.of k k)).X (n + 1)) :
      p n (((singularChains k).obj X).d (n + 1) n (I.f (n + 1) c)) =
        j n (((S : SSet).chainComplex (ModuleCat.of k k)).d (n + 1) n c) := by
    erw [I.comm_apply n.succ n c]
    exact hp n _
  have hgd (n : ℕ) (σ : (S : SSet) _⦋n + 1⦌) :
      p n (((singularChains k).obj X).d (n + 1) n (simplexChain (S.ι.app _ σ) 1)) =
        j n (((S : SSet).chainComplex (ModuleCat.of k k)).d (n + 1) n
          ((S : SSet).ιChainComplex (R := ModuleCat.of k k) σ 1)) :=
    (congrArg (fun c ↦ p n (((singularChains k).obj X).d (n + 1) n c))
      (hi (n + 1) σ)).symm.trans (hd n _)
  let T (n : ℕ) : Set ((TopCat.toSSet.obj X) _⦋n⦌) := S.obj (op ⦋n⦌)
  have hT (n : ℕ) (σ) (hσ : σ ∈ T (n + 1)) (i : Fin (n + 2)) :
      (TopCat.toSSet.obj X).δ i σ ∈ T n :=
    ((S : SSet).δ i (⟨σ, hσ⟩ : (S : SSet) _⦋n + 1⦌)).property
  have hp₀ (σ) (hσ : σ ∈ T 0) :
      ((singularChains k).obj Y).d 2 1 (p 0 (simplexChain σ 1)) =
        H.hom 0 1 (simplexChain σ 1) - K.hom 0 1 (simplexChain σ 1) := by
    let τ : (S : SSet) _⦋0⦌ := ⟨σ, hσ⟩
    have he := hj₀ ((S : SSet).ιChainComplex (R := ModuleCat.of k k) τ 1)
    rw [hi 0 τ] at he
    change ((singularChains k).obj Y).d 2 1 (p 0 (simplexChain (S.ι.app _ τ) 1)) = _
    exact (congrArg (((singularChains k).obj Y).d 2 1) (hg 0 τ)).trans he
  have hps (n : ℕ) (σ) (hσ : σ ∈ T (n + 1)) :
      ((singularChains k).obj Y).d (n + 3) (n + 2) (p (n + 1) (simplexChain σ 1)) =
        H.hom (n + 1) (n + 2) (simplexChain σ 1) - K.hom (n + 1) (n + 2) (simplexChain σ 1) +
          p n (((singularChains k).obj X).d (n + 1) n (simplexChain σ 1)) := by
    let τ : (S : SSet) _⦋n + 1⦌ := ⟨σ, hσ⟩
    have he := hj n ((S : SSet).ιChainComplex (R := ModuleCat.of k k) τ 1)
    rw [hi (n + 1) τ, ← hg (n + 1) τ, ← hgd n τ] at he
    exact he
  obtain ⟨J, hJ, hJ₀, hJs⟩ :=
    exists_singularChains_secondHomotopy_of_homotopies_relative H K T hT p hp₀ hps
  refine ⟨J, ?_, hJ₀, hJs⟩
  intro n
  exact singularChains_restrict_linearMap_ext S n (((singularChains k).obj Y).X (n + 2))
    (J n) (j n) (fun σ ↦ (hJ n _ σ.property).trans (hg n σ))

end TauCeti
