/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Linear.Basic
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Cap products on homology from the boundary formula

Let `K` be a cochain complex of `k`-modules and `E`, `B` chain complexes in a `k`-linear abelian
category, all indexed by `ℕ`. A *cap product* (`TauCeti.CapProduct`) is a family of
`k`-linear maps `K^p ⟶ Hom(E_n, B_q)`, `φ ↦ (x ↦ x ⌢ φ)`, for `p + q = n`, satisfying the
boundary formula `∂(x ⌢ φ) = (-1)^p (∂x ⌢ φ - x ⌢ δφ)`.

From the boundary formula alone, capping with a cocycle sends cycles to cycles and boundaries to
boundaries, and capping with a coboundary is zero on homology. So a cap product descends to a
`k`-linear map `Hᵖ(K) ⟶ (Hₙ(E) ⟶ H_q(B))` (`TauCeti.CapProduct.cap`), which on the
classes of a cocycle and a cycle is the class of their cap product
(`TauCeti.CapProduct.cap_homologyπ`).

The cochains need not be homomorphisms into a fixed coefficient object: singular cochains with
values in a local coefficient system are a cochain complex of modules whose cap product with chains
twisted by a second local system is of this form.

## Main definitions and results

* `TauCeti.CapProduct`: a family of cap products satisfying the boundary formula.
* `TauCeti.CapProduct.capCycles`: the cap product of a cycle and a cocycle.
* `TauCeti.CapProduct.cap`: the cap product on (co)homology, with
  `TauCeti.CapProduct.cap_homologyπ` computing it on classes.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3, the cap product and its boundary formula.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe v u w

namespace TauCeti

variable {C : Type u} [Category.{v} C] {k : Type w} [Ring k]

section Chain

variable [Preadditive C] [Linear k C]

variable (k) in
/-- A **cap product** of a cochain complex `K` of `k`-modules on chain complexes `E` and `B`: for
`p + q = n`, `k`-linear maps sending a cochain `φ ∈ Kᵖ` to a morphism `x ↦ x ⌢ φ` from `E_n` to
`B_q`, satisfying the boundary formula `∂(x ⌢ φ) = (-1)^p (∂x ⌢ φ - x ⌢ δφ)`. -/
structure CapProduct (K : CochainComplex (ModuleCat.{v} k) ℕ) (E B : ChainComplex C ℕ) where
  /-- The cap product with a cochain of degree `p`, from degree `p + q = n` to degree `q`. -/
  capChain (p q n : ℕ) (h : p + q = n) : K.X p →ₗ[k] (E.X n ⟶ B.X q)
  /-- **The boundary formula**: `∂(x ⌢ φ) = (-1)^p (∂x ⌢ φ - x ⌢ δφ)`. -/
  capChain_comp_d (p q n : ℕ) (h : p + q = n) (φ : K.X p) :
    capChain p (q + 1) (n + 1) (by omega) φ ≫ B.d (q + 1) q =
      ((-1 : ℤ) ^ p) • (E.d (n + 1) n ≫ capChain p q n h φ -
        capChain (p + 1) q (n + 1) (by omega) (K.d p (p + 1) φ))

namespace CapProduct

variable {K K' : CochainComplex (ModuleCat.{v} k) ℕ} {E E' B B' : ChainComplex C ℕ}

/-- A cap product transported along isomorphisms of complexes `K' ≅ K`, `E' ≅ E` and `B ≅ B'`:
the cochain and the chain are carried to `K` and `E`, capped, and the result carried to `B'`. -/
def ofIso (P : CapProduct k K E B) (eK : K' ≅ K) (eE : E' ≅ E) (eB : B ≅ B') :
    CapProduct k K' E' B' where
  capChain p q n h :=
    { toFun φ := eE.hom.f n ≫ P.capChain p q n h (eK.hom.f p φ) ≫ eB.hom.f q
      map_add' φ φ' := by
        rw [map_add, map_add, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' r φ := by
        rw [map_smul, map_smul, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply] }
  capChain_comp_d p q n h φ := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hK : eK.hom.f (p + 1) (K'.d p (p + 1) φ) = K.d p (p + 1) (eK.hom.f p φ) :=
      (ConcreteCategory.congr_hom (eK.hom.comm p (p + 1)) φ).symm
    rw [Category.assoc, Category.assoc, eB.hom.comm, ← Category.assoc
        (P.capChain p (q + 1) (n + 1) _ _), P.capChain_comp_d p q n h, hK, ← eE.hom.comm_assoc]
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Preadditive.sub_comp,
      Preadditive.comp_sub, Category.assoc]

/-- The transported cap product carries the cochain and the chain along the isomorphisms, caps, and
carries the result back. -/
@[simp]
lemma ofIso_capChain (P : CapProduct k K E B) (eK : K' ≅ K) (eE : E' ≅ E) (eB : B ≅ B')
    (p q n : ℕ) (h : p + q = n) (φ : K'.X p) :
    (P.ofIso eK eE eB).capChain p q n h φ =
      eE.hom.f n ≫ P.capChain p q n h (eK.hom.f p φ) ≫ eB.hom.f q :=
  (rfl)

end CapProduct

end Chain

namespace CapProduct

variable [Abelian C] [Linear k C] {K : CochainComplex (ModuleCat.{v} k) ℕ}
  {E B : ChainComplex C ℕ} (P : CapProduct k K E B)

/-- The boundary formula for the cap product with a cocycle: `∂(x ⌢ φ) = (-1)^p ∂x ⌢ φ`. -/
lemma capChain_comp_d_of_cycles (p q n : ℕ) (h : p + q = n) (φ : K.cycles p) :
    P.capChain p (q + 1) (n + 1) (by omega) (K.iCycles p φ) ≫ B.d (q + 1) q =
      ((-1 : ℤ) ^ p) • (E.d (n + 1) n ≫ P.capChain p q n h (K.iCycles p φ)) := by
  have hφ : K.d p (p + 1) (K.iCycles p φ) = 0 :=
    ConcreteCategory.congr_hom (K.iCycles_d p (p + 1)) φ
  rw [P.capChain_comp_d p q n h, hφ, map_zero, sub_zero]

/-- Capping a cycle with a fixed cocycle, as a map of cycles. -/
private def capCyclesOf (p q n : ℕ) (h : p + q = n) (φ : K.cycles p) :
    E.cycles n ⟶ B.cycles q :=
  B.liftCycles (E.iCycles n ≫ P.capChain p q n h (K.iCycles p φ))
    ((ComplexShape.down ℕ).next q) rfl (by
      cases q with
      | zero => rw [B.shape _ _ (by simp), comp_zero]
      | succ q =>
        obtain rfl : n = p + q + 1 := by omega
        rw [ChainComplex.next_nat_succ, Category.assoc,
          P.capChain_comp_d_of_cycles p q _ rfl, Preadditive.comp_zsmul, iCycles_d_assoc,
          zero_comp, smul_zero])

@[reassoc]
private lemma capCyclesOf_i (p q n : ℕ) (h : p + q = n) (φ : K.cycles p) :
    capCyclesOf P p q n h φ ≫ B.iCycles q =
      E.iCycles n ≫ P.capChain p q n h (K.iCycles p φ) :=
  B.liftCycles_i _ _ _ _

/-- **The cap product of a cycle and a cocycle**: capping with a cocycle of degree `p` sends the
cycles of `E` of degree `n = p + q` to cycles of `B` of degree `q`, by the boundary formula; this
is `k`-linear in the cocycle. -/
def capCycles (p q n : ℕ) (h : p + q = n) : K.cycles p →ₗ[k] (E.cycles n ⟶ B.cycles q) where
  toFun φ := capCyclesOf P p q n h φ
  map_add' φ φ' := by
    rw [← cancel_mono (B.iCycles q), Preadditive.add_comp, capCyclesOf_i, capCyclesOf_i,
      capCyclesOf_i, map_add, map_add, Preadditive.comp_add]
  map_smul' r φ := by
    rw [← cancel_mono (B.iCycles q), Linear.smul_comp, capCyclesOf_i, capCyclesOf_i, map_smul,
      RingHom.id_apply, map_smul, Linear.comp_smul]

/-- On underlying chains, the cap product of a cycle and a cocycle is the cap product of the chain
and the cochain. -/
@[reassoc (attr := simp)]
lemma capCycles_i (p q n : ℕ) (h : p + q = n) (φ : K.cycles p) :
    P.capCycles p q n h φ ≫ B.iCycles q = E.iCycles n ≫ P.capChain p q n h (K.iCycles p φ) :=
  capCyclesOf_i P p q n h φ

/-- The cap product of a boundary and a cocycle is a boundary. -/
private lemma toCycles_capCycles (p q n : ℕ) (h : p + q = n) (φ : K.cycles p) :
    E.toCycles (n + 1) n ≫ P.capCycles p q n h φ =
      (((-1 : ℤ) ^ p) • P.capChain p (q + 1) (n + 1) (by omega) (K.iCycles p φ)) ≫
        B.toCycles (q + 1) q := by
  rw [← cancel_mono (B.iCycles q), Category.assoc, capCycles_i, toCycles_i_assoc,
    Category.assoc, toCycles_i, Preadditive.zsmul_comp, P.capChain_comp_d_of_cycles p q n h]
  simp [smul_smul, ← mul_pow]

/-- The cap product of a cycle and a coboundary is a boundary. -/
private lemma capCycles_toCycles (i q n : ℕ) (h : i + 1 + q = n) (x : K.X i) :
    P.capCycles (i + 1) q n h (K.toCycles i (i + 1) x) =
      (-((-1 : ℤ) ^ i) • (E.iCycles n ≫ P.capChain i (q + 1) n (by omega) x)) ≫
        B.toCycles (q + 1) q := by
  obtain rfl : n = i + q + 1 := by omega
  have hd := P.capChain_comp_d i q (i + q) rfl x
  have hx : K.iCycles (i + 1) (K.toCycles i (i + 1) x) = K.d i (i + 1) x :=
    ConcreteCategory.congr_hom (K.toCycles_i i (i + 1)) x
  have hd' : P.capChain (i + 1) q (i + q + 1) h (K.d i (i + 1) x) =
      E.d (i + q + 1) (i + q) ≫ P.capChain i q (i + q) rfl x -
        ((-1 : ℤ) ^ i) • (P.capChain i (q + 1) (i + q + 1) (by omega) x ≫ B.d (q + 1) q) := by
    rw [hd, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, sub_sub_cancel]
  rw [← cancel_mono (B.iCycles q), Category.assoc, capCycles_i, toCycles_i, hx, hd',
    Preadditive.comp_sub, iCycles_d_assoc, zero_comp, zero_sub, Preadditive.zsmul_comp,
    Category.assoc, Preadditive.comp_zsmul, neg_smul]

/-- Capping with a fixed cocycle, on homology. -/
private def capHomologyOfCycles (p q n : ℕ) (h : p + q = n) (φ : K.cycles p) :
    E.homology n ⟶ B.homology q :=
  (CokernelCofork.IsColimit.desc' (E.homologyIsCokernel (n + 1) n (by simp))
    (P.capCycles p q n h φ ≫ B.homologyπ q)
    (by rw [← Category.assoc, toCycles_capCycles, Category.assoc, toCycles_comp_homologyπ,
      comp_zero])).val

private lemma homologyπ_capHomologyOfCycles (p q n : ℕ) (h : p + q = n) (φ : K.cycles p) :
    E.homologyπ n ≫ capHomologyOfCycles P p q n h φ = P.capCycles p q n h φ ≫ B.homologyπ q :=
  (CokernelCofork.IsColimit.desc' (E.homologyIsCokernel (n + 1) n (by simp)) _ _).property

/-- Capping with a coboundary is zero on homology. -/
private lemma capHomologyOfCycles_toCycles (p q n : ℕ) (h : p + q = n) (i : ℕ) (x : K.X i) :
    capHomologyOfCycles P p q n h (K.toCycles i p x) = 0 := by
  rw [← cancel_epi (E.homologyπ n), homologyπ_capHomologyOfCycles, comp_zero]
  by_cases hip : (ComplexShape.up ℕ).Rel i p
  · obtain rfl : i + 1 = p := hip
    rw [capCycles_toCycles, Category.assoc, toCycles_comp_homologyπ, comp_zero]
  · rw [K.toCycles_eq_zero hip]
    simp

/-- Capping with a cocycle on homology, as a `k`-linear function of the cocycle. -/
private def capCyclesHomology (p q n : ℕ) (h : p + q = n) :
    K.cycles p ⟶ ModuleCat.of k (E.homology n ⟶ B.homology q) :=
  ModuleCat.ofHom (X := K.cycles p)
    { toFun φ := capHomologyOfCycles P p q n h φ
      map_add' φ φ' := by
        rw [← cancel_epi (E.homologyπ n), Preadditive.comp_add, homologyπ_capHomologyOfCycles,
          homologyπ_capHomologyOfCycles, homologyπ_capHomologyOfCycles, map_add,
          Preadditive.add_comp]
      map_smul' r φ := by
        rw [← cancel_epi (E.homologyπ n), RingHom.id_apply, Linear.comp_smul,
          homologyπ_capHomologyOfCycles, homologyπ_capHomologyOfCycles, map_smul,
          Linear.smul_comp] }

/-- Capping with a coboundary is zero on homology. -/
private lemma toCycles_comp_capCyclesHomology (p q n : ℕ) (h : p + q = n) :
    K.toCycles ((ComplexShape.up ℕ).prev p) p ≫ capCyclesHomology P p q n h = 0 := by
  ext x : 2
  exact capHomologyOfCycles_toCycles P p q n h _ x

/-- **The cap product on (co)homology**, `Hᵖ(K) ⟶ (Hₙ(E) ⟶ H_q(B))` for `p + q = n`: on the
classes of a cocycle `φ` and a cycle `x`, the class of `x ⌢ φ`
(`TauCeti.CapProduct.cap_homologyπ`). -/
def cap (p q n : ℕ) (h : p + q = n) : K.homology p →ₗ[k] (E.homology n ⟶ B.homology q) :=
  (CokernelCofork.IsColimit.desc' (K.homologyIsCokernel _ p rfl)
    (capCyclesHomology P p q n h) (toCycles_comp_capCyclesHomology P p q n h)).val.hom

/-- **The cap product on classes**: capping the class of a cycle with the class of a cocycle `φ`
is the class of the cap product of the cycle with `φ`. -/
@[reassoc (attr := simp)]
lemma cap_homologyπ (p q n : ℕ) (h : p + q = n) (φ : K.cycles p) :
    E.homologyπ n ≫ P.cap p q n h (K.homologyπ p φ) = P.capCycles p q n h φ ≫ B.homologyπ q := by
  have hfac := ConcreteCategory.congr_hom (CokernelCofork.IsColimit.desc'
    (K.homologyIsCokernel _ p rfl) (capCyclesHomology P p q n h)
    (toCycles_comp_capCyclesHomology P p q n h)).property φ
  rw [cap]
  exact (congrArg (E.homologyπ n ≫ ·) hfac).trans (homologyπ_capHomologyOfCycles P p q n h φ)

section Naturality

variable {K' : CochainComplex (ModuleCat.{v} k) ℕ} {E' B' : ChainComplex C ℕ}
  (P' : CapProduct k K' E' B') (fK : K ⟶ K') (fE : E ⟶ E') (fB : B ⟶ B')
  (hf : ∀ (p q n : ℕ) (h : p + q = n) (φ : K.X p),
    fE.f n ≫ P'.capChain p q n h (fK.f p φ) = P.capChain p q n h φ ≫ fB.f q)

include hf in
/-- **Naturality of the cap product of a cycle and a cocycle**: if a cochain map `fK` and chain
maps `fE` and `fB` are compatible with the cap products on chains, they are compatible with the cap
products of cycles and cocycles. -/
lemma capCycles_naturality (p q n : ℕ) (h : p + q = n) (φ : K.cycles p) :
    cyclesMap fE n ≫ P'.capCycles p q n h (cyclesMap fK p φ) =
      P.capCycles p q n h φ ≫ cyclesMap fB q := by
  have hφ : K'.iCycles p (cyclesMap fK p φ) = fK.f p (K.iCycles p φ) :=
    ConcreteCategory.congr_hom (cyclesMap_i fK p) φ
  rw [← cancel_mono (B'.iCycles q), Category.assoc, capCycles_i, cyclesMap_i_assoc, hφ, hf,
    Category.assoc, cyclesMap_i, capCycles_i_assoc]

include hf in
/-- **Naturality of the cap product on (co)homology**: if a cochain map `fK` and chain maps `fE` and
`fB` are compatible with the cap products on chains, `fE_* x ⌢ fK^* α = fB_* (x ⌢ α)`. -/
lemma cap_naturality (p q n : ℕ) (h : p + q = n) (α : K.homology p) :
    homologyMap fE n ≫ P'.cap p q n h (homologyMap fK p α) =
      P.cap p q n h α ≫ homologyMap fB q := by
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p α
  have hα : homologyMap fK p (K.homologyπ p φ) = K'.homologyπ p (cyclesMap fK p φ) :=
    ConcreteCategory.congr_hom (homologyπ_naturality fK p) φ
  rw [hα, ← cancel_epi (E.homologyπ n), homologyπ_naturality_assoc, cap_homologyπ,
    cap_homologyπ_assoc, homologyπ_naturality, ← Category.assoc, ← Category.assoc,
    P.capCycles_naturality P' fK fE fB hf]

end Naturality

section Projection

variable {K' : CochainComplex (ModuleCat.{v} k) ℕ} {E' B' : ChainComplex C ℕ}
  (P' : CapProduct k K' E' B') (fK : K ⟶ K') (fE : E' ⟶ E) (fB : B' ⟶ B)
  (hf : ∀ (p q n : ℕ) (h : p + q = n) (φ : K.X p),
    P'.capChain p q n h (fK.f p φ) ≫ fB.f q = fE.f n ≫ P.capChain p q n h φ)

include hf in
/-- **The projection formula for the cap product on (co)homology**: if a cochain map `fK`, a chain
map `fE` of the capped chains in the opposite direction, and a chain map `fB` of the results are
compatible with the cap products on chains, then `fB_* (x ⌢ fK_* α) = fE_* x ⌢ α`. For a map of
spaces, `fK` pulls cochains back and `fE`, `fB` push chains forward. -/
lemma cap_homologyMap_comp_homologyMap (p q n : ℕ) (h : p + q = n) (α : K.homology p) :
    P'.cap p q n h (homologyMap fK p α) ≫ homologyMap fB q =
      homologyMap fE n ≫ P.cap p q n h α := by
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p α
  have hα : homologyMap fK p (K.homologyπ p φ) = K'.homologyπ p (cyclesMap fK p φ) :=
    ConcreteCategory.congr_hom (homologyπ_naturality fK p) φ
  have hφ : K'.iCycles p (cyclesMap fK p φ) = fK.f p (K.iCycles p φ) :=
    ConcreteCategory.congr_hom (cyclesMap_i fK p) φ
  rw [hα, ← cancel_epi (E'.homologyπ n), P'.cap_homologyπ_assoc, homologyπ_naturality_assoc,
    P.cap_homologyπ, homologyπ_naturality, ← Category.assoc, ← Category.assoc]
  -- Both sides are classes of cycles, compared on underlying chains by `hf`.
  congr 1
  rw [← cancel_mono (B.iCycles q), Category.assoc, cyclesMap_i, P'.capCycles_i_assoc,
    Category.assoc, P.capCycles_i, cyclesMap_i_assoc, hφ, hf]

end Projection

end CapProduct

end TauCeti
