/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.KisinModule.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Transport
import TauCeti.LinearAlgebra.TensorProduct.Map

/-!
# Tensor products of Kisin modules

The tensor product of Kisin modules of `E`-heights at most `h` and `k` has `E`-height at most
`h + k`, with Frobenius `m ⊗ n ↦ φ(m) ⊗ φ(n)`. This makes Kisin modules a symmetric monoidal
category, with the unit `(S, σ)` and the structure isomorphisms of the underlying modules.
The forgetful functor to modules is symmetric monoidal. Coherence is transported from
`ModuleCat` using `CategoryTheory.Monoidal.induced`, following the construction of
`TauCeti.FiniteIsocrystal.instMonoidalCategory`.

The height estimate is proved for arbitrary semilinear endomorphisms over a commutative
semiring, without freeness or finiteness assumptions. Applied to finite free modules, it
supplies tensor products in the effective part of the Breuil–Kisin category. In particular,
tensoring two rank-one modules multiplies their Frobenius coefficients.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §2.1.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace LinearMap

variable {S M N : Type*} [CommSemiring S] [AddCommMonoid M] [Module S M]
  [AddCommMonoid N] [Module S N] {σ : S →+* S}

/-- Tensoring semilinear endomorphisms adds their `E`-height bounds. -/
theorem HasHeightLE.tensor {φ : M →ₛₗ[σ] M} {ψ : N →ₛₗ[σ] N} {E : S} {h k : ℕ}
    (hφ : φ.HasHeightLE E h) (hψ : ψ.HasHeightLE E k) :
    (TensorProduct.map φ ψ).HasHeightLE E (h + k) := by
  let P := Submodule.span S (Set.range (TensorProduct.map φ ψ))
  have hle : Submodule.map₂ (TensorProduct.mk S M N)
      (Submodule.span S (Set.range φ)) (Submodule.span S (Set.range ψ)) ≤ P := by
    rw [Submodule.map₂_span_span, Submodule.span_le]
    rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨m ⊗ₜ n, TensorProduct.map_tmul _ _ _ _⟩
  rw [hasHeightLE_iff]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul m n =>
      have hm := hle (Submodule.apply_mem_map₂ (TensorProduct.mk S M N)
        (hasHeightLE_iff.mp hφ m) (hasHeightLE_iff.mp hψ n))
      simpa only [TensorProduct.mk_apply, smul_tmul_smul, ← pow_add] using hm
  | add x y hx hy => simpa only [smul_add] using P.add_mem hx hy

end LinearMap

universe u

namespace TauCeti.KisinModule

variable {S : Type u} [CommRing S] {σ : S →+* S} {E : S}

namespace instMonoidalCategory

/-- Auxiliary tensor object for the monoidal instance, with Frobenius `φ ⊗ φ`. -/
abbrev tensorObj (M N : KisinModule σ E) : KisinModule σ E :=
  of (M ⊗[S] N) (TensorProduct.map M.frobenius N.frobenius) <| by
    obtain ⟨h, hM⟩ := M.exists_hasHeightLE
    obtain ⟨k, hN⟩ := N.exists_hasHeightLE
    exact ⟨h + k, hM.tensor hN⟩

/-- Auxiliary tensor morphism for the monoidal instance, tensoring the underlying maps. -/
def tensorHom {M M' N N' : KisinModule σ E} (f : M ⟶ M') (g : N ⟶ N') :
    tensorObj M N ⟶ tensorObj M' N' := by
  have h : (TensorProduct.map f.hom g.hom).comp (TensorProduct.map M.frobenius N.frobenius) =
      (TensorProduct.map M'.frobenius N'.frobenius).comp (TensorProduct.map f.hom g.hom) := by
    have hf : f.hom.comp M.frobenius = M'.frobenius.comp f.hom :=
      LinearMap.ext f.hom_frobenius
    have hg : g.hom.comp N.frobenius = N'.frobenius.comp g.hom :=
      LinearMap.ext g.hom_frobenius
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, hf, hg]
  exact ofHom (TensorProduct.map f.hom g.hom) (DFunLike.congr_fun h)

/-- Auxiliary associator for the monoidal instance. -/
def associator (M N P : KisinModule σ E) :
    tensorObj (tensorObj M N) P ≅ tensorObj M (tensorObj N P) :=
  isoMk (TensorProduct.assoc S M N P)
    (TensorProduct.assoc_map_map M.frobenius N.frobenius P.frobenius)

/-- Auxiliary left unitor for the monoidal instance. -/
def leftUnitor (M : KisinModule σ E) : tensorObj (unit σ E) M ≅ M := by
  refine isoMk (TensorProduct.lid S M) fun x ↦ ?_
  -- The carrier and module structure of `unit σ E` are those of `S` by definition.
  have h (x : S ⊗[S] M) :
      TensorProduct.lid S M (TensorProduct.map σ.toSemilinearMap M.frobenius x) =
        M.frobenius (TensorProduct.lid S M x) := by
    simpa using TensorProduct.lid_map σ.toSemilinearMap M.frobenius x
  exact (congrArg (fun F : S →ₛₗ[σ] S ↦
    TensorProduct.lid S M (TensorProduct.map F M.frobenius x)) unit_frobenius).trans (h x)

/-- Auxiliary right unitor for the monoidal instance, obtained by swapping the factors. -/
def rightUnitor (M : KisinModule σ E) : tensorObj M (unit σ E) ≅ M := by
  refine isoMk (TensorProduct.rid S M) fun x ↦ ?_
  -- As for the left unitor, the carrier of `unit σ E` is definitionally `S`.
  have h (x : M ⊗[S] S) :
      TensorProduct.rid S M (TensorProduct.map M.frobenius σ.toSemilinearMap x) =
        M.frobenius (TensorProduct.rid S M x) := by
    rw [← TensorProduct.lid_comm (TensorProduct.map M.frobenius σ.toSemilinearMap x),
      ← TensorProduct.map_comm, TensorProduct.lid_map]
    simp
  exact (congrArg (fun F : S →ₛₗ[σ] S ↦
    TensorProduct.rid S M (TensorProduct.map M.frobenius F x)) unit_frobenius).trans (h x)

end instMonoidalCategory

open instMonoidalCategory

instance : MonoidalCategoryStruct (KisinModule σ E) where
  tensorObj := tensorObj
  whiskerLeft M _ _ g := tensorHom (𝟙 M) g
  whiskerRight f N := tensorHom f (𝟙 N)
  tensorHom := tensorHom
  tensorUnit := unit σ E
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

@[simp]
theorem tensorObj_frobenius (M N : KisinModule σ E) :
    (M ⊗ N).frobenius = TensorProduct.map M.frobenius N.frobenius :=
  (rfl)

-- Simplify pure tensors before rewriting the map across the bundled carrier.
@[simp↓]
theorem tensorObj_frobenius_tmul (M N : KisinModule σ E) (m : M) (n : N) :
    (M ⊗ N).frobenius (m ⊗ₜ n) = M.frobenius m ⊗ₜ N.frobenius n := by
  rw [tensorObj_frobenius, TensorProduct.map_tmul]

/-- Tensor products add the bounds on `E`-height. -/
theorem heightLE_tensorObj {M N : KisinModule σ E} {h k : ℕ}
    (hM : heightLE σ E h M) (hN : heightLE σ E k N) :
    heightLE σ E (h + k) (M ⊗ N) := by
  rw [heightLE_iff, tensorObj_frobenius]
  exact (heightLE_iff.mp hM).tensor (heightLE_iff.mp hN)

/-- Morphisms out of a tensor product agree if they agree on pure tensors. -/
theorem tensorObj_hom_ext {M N P : KisinModule σ E} {f g : M ⊗ N ⟶ P}
    (h : ∀ (m : M) (n : N), f.hom (m ⊗ₜ n) = g.hom (m ⊗ₜ n)) : f = g :=
  hom_ext (TensorProduct.ext' h)

@[simp]
theorem tensorHom_hom {M M' N N' : KisinModule σ E} (f : M ⟶ M') (g : N ⟶ N') :
    (f ⊗ₘ g).hom = TensorProduct.map f.hom g.hom :=
  (rfl)

/-- Tensoring morphisms acts on both factors of a pure tensor. -/
@[simp↓]
theorem tensorHom_hom_tmul {M M' N N' : KisinModule σ E} (f : M ⟶ M') (g : N ⟶ N')
    (m : M) (n : N) : (f ⊗ₘ g).hom (m ⊗ₜ n) = f.hom m ⊗ₜ g.hom n := by
  rw [tensorHom_hom, TensorProduct.map_tmul]

@[simp]
theorem tensorObj_toModuleCat (M N : KisinModule σ E) :
    (M ⊗ N).toModuleCat = M.toModuleCat ⊗ N.toModuleCat :=
  (rfl)

@[simp]
theorem tensorUnit_toModuleCat :
    (𝟙_ (KisinModule σ E)).toModuleCat = 𝟙_ (ModuleCat S) :=
  (rfl)

@[simp]
theorem associator_hom_hom (M N P : KisinModule σ E) :
    (α_ M N P).hom.hom = (TensorProduct.assoc S M N P).toLinearMap :=
  isoMk_hom_hom _ _

@[simp]
theorem associator_inv_hom (M N P : KisinModule σ E) :
    (α_ M N P).inv.hom = (TensorProduct.assoc S M N P).symm.toLinearMap :=
  isoMk_inv_hom _ _

@[simp]
theorem leftUnitor_hom_hom (M : KisinModule σ E) :
    (λ_ M).hom.hom = (TensorProduct.lid S M).toLinearMap :=
  isoMk_hom_hom _ _

@[simp]
theorem leftUnitor_inv_hom (M : KisinModule σ E) :
    (λ_ M).inv.hom = (TensorProduct.lid S M).symm.toLinearMap :=
  isoMk_inv_hom _ _

@[simp]
theorem rightUnitor_hom_hom (M : KisinModule σ E) :
    (ρ_ M).hom.hom = (TensorProduct.rid S M).toLinearMap :=
  isoMk_hom_hom _ _

@[simp]
theorem rightUnitor_inv_hom (M : KisinModule σ E) :
    (ρ_ M).inv.hom = (TensorProduct.rid S M).symm.toLinearMap :=
  isoMk_inv_hom _ _

/-- Reassociation sends `(m ⊗ n) ⊗ p` to `m ⊗ (n ⊗ p)`. -/
@[simp↓]
theorem associator_hom_hom_tmul (M N P : KisinModule σ E) (m : M) (n : N) (p : P) :
    (α_ M N P).hom.hom ((m ⊗ₜ n) ⊗ₜ p) =
      TensorProduct.tmul S (N := (N ⊗ P : KisinModule σ E)) m (n ⊗ₜ p) := by
  rw [associator_hom_hom, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul]

/-- The left unitor sends `s ⊗ m` to `s • m`. -/
@[simp↓]
theorem leftUnitor_hom_hom_tmul (M : KisinModule σ E) (s : S) (m : M) :
    (λ_ M).hom.hom (s ⊗ₜ m) = s • m := by
  rw [leftUnitor_hom_hom]
  exact TensorProduct.lid_tmul m s

/-- The right unitor sends `m ⊗ s` to `s • m`. -/
@[simp↓]
theorem rightUnitor_hom_hom_tmul (M : KisinModule σ E) (m : M) (s : S) :
    (ρ_ M).hom.hom (m ⊗ₜ s) = s • m := by
  rw [rightUnitor_hom_hom]
  exact TensorProduct.rid_tmul m s

/-- Kisin modules form a monoidal category, with coherence transported from `ModuleCat`. -/
instance : MonoidalCategory (KisinModule σ E) :=
  Monoidal.induced (forget₂ (KisinModule σ E) (ModuleCat S))
    { μIso _ _ := Iso.refl _
      εIso := Iso.refl _
      -- The underlying structure maps are the same tensor equivalences as in `ModuleCat`.
      associator_eq M N P := by
        apply ModuleCat.MonoidalCategory.tensor_ext₃'
        intro m n p
        simp only [forget₂_map, associator_hom_hom]
        rfl
      leftUnitor_eq M := by
        apply ModuleCat.MonoidalCategory.tensor_ext
        intro s m
        simp only [forget₂_map, leftUnitor_hom_hom]
        rfl
      rightUnitor_eq M := by
        apply ModuleCat.MonoidalCategory.tensor_ext
        intro m s
        simp only [forget₂_map, rightUnitor_hom_hom]
        rfl }

@[simp]
theorem whiskerLeft_hom (M : KisinModule σ E) {N N' : KisinModule σ E} (g : N ⟶ N') :
    (M ◁ g).hom = g.hom.lTensor M := by
  rw [← id_tensorHom, tensorHom_hom, hom_id, LinearMap.lTensor_def]

@[simp]
theorem whiskerRight_hom {M M' : KisinModule σ E} (f : M ⟶ M') (N : KisinModule σ E) :
    (f ▷ N).hom = f.hom.rTensor N := by
  rw [← tensorHom_id, tensorHom_hom, hom_id, LinearMap.rTensor_def]

/-- Left whiskering acts on the second factor of a pure tensor. -/
@[simp↓]
theorem whiskerLeft_hom_tmul (M : KisinModule σ E) {N N' : KisinModule σ E}
    (g : N ⟶ N') (m : M) (n : N) : (M ◁ g).hom (m ⊗ₜ n) = m ⊗ₜ g.hom n := by
  rw [whiskerLeft_hom, LinearMap.lTensor_tmul]

/-- Right whiskering acts on the first factor of a pure tensor. -/
@[simp↓]
theorem whiskerRight_hom_tmul {M M' : KisinModule σ E} (f : M ⟶ M')
    (N : KisinModule σ E) (m : M) (n : N) : (f ▷ N).hom (m ⊗ₜ n) = f.hom m ⊗ₜ n := by
  rw [whiskerRight_hom, LinearMap.rTensor_tmul]

/-- The forgetful functor to modules is monoidal. -/
instance : (forget₂ (KisinModule σ E) (ModuleCat S)).Monoidal :=
  Monoidal.fromInducedMonoidal _ _

@[simp]
theorem forget₂_μ (M N : KisinModule σ E) :
    Functor.LaxMonoidal.μ (forget₂ (KisinModule σ E) (ModuleCat S)) M N =
      𝟙 (M.toModuleCat ⊗ N.toModuleCat) :=
  (rfl)

@[simp]
theorem forget₂_ε : Functor.LaxMonoidal.ε (forget₂ (KisinModule σ E) (ModuleCat S)) =
    𝟙 (𝟙_ (ModuleCat S)) :=
  (rfl)

@[simp]
theorem forget₂_δ (M N : KisinModule σ E) :
    Functor.OplaxMonoidal.δ (forget₂ (KisinModule σ E) (ModuleCat S)) M N =
      𝟙 (M.toModuleCat ⊗ N.toModuleCat) :=
  (rfl)

@[simp]
theorem forget₂_η : Functor.OplaxMonoidal.η (forget₂ (KisinModule σ E) (ModuleCat S)) =
    𝟙 (𝟙_ (ModuleCat S)) :=
  (rfl)

namespace instMonoidalCategory

/-- Auxiliary tensor swap for the braided instance. -/
def tensorSwap (M N : KisinModule σ E) : M ⊗ N ≅ N ⊗ M :=
  isoMk (TensorProduct.comm S M N) fun x ↦
    (TensorProduct.map_comm N.frobenius M.frobenius x).symm

private theorem forget₂_tensorSwap (M N : KisinModule σ E) :
    Functor.LaxMonoidal.μ (forget₂ (KisinModule σ E) (ModuleCat S)) M N ≫
        (forget₂ (KisinModule σ E) (ModuleCat S)).map (tensorSwap M N).hom =
      (β_ M.toModuleCat N.toModuleCat).hom ≫
        Functor.LaxMonoidal.μ (forget₂ (KisinModule σ E) (ModuleCat S)) N M := by
  rw [forget₂_μ, forget₂_μ]
  -- Both braidings are definitionally `TensorProduct.comm` on underlying modules;
  -- the comparison maps are identity linear maps.
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  simp only [tensorSwap, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
    LinearMap.id_apply, forget₂_map, isoMk_hom_hom]
  rfl

end instMonoidalCategory

/-- The tensor swap makes Kisin modules a braided category. -/
instance : BraidedCategory (KisinModule σ E) :=
  .ofFaithful (forget₂ (KisinModule σ E) (ModuleCat S)) tensorSwap
    (by exact forget₂_tensorSwap)

@[simp]
theorem braiding_hom_hom (M N : KisinModule σ E) :
    (β_ M N).hom.hom = (TensorProduct.comm S M N).toLinearMap :=
  isoMk_hom_hom _ _

/-- The braiding exchanges the two factors of a pure tensor. -/
@[simp↓]
theorem braiding_hom_hom_tmul (M N : KisinModule σ E) (m : M) (n : N) :
    (β_ M N).hom.hom (m ⊗ₜ n) = n ⊗ₜ m := by
  rw [braiding_hom_hom, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul]

/-- The forgetful functor to modules preserves the tensor swap. -/
instance : (forget₂ (KisinModule σ E) (ModuleCat S)).Braided where
  braided := by exact forget₂_tensorSwap

/-- The tensor swap is involutive, so Kisin modules form a symmetric monoidal category. -/
instance : SymmetricCategory (KisinModule σ E) :=
  .ofFaithful (forget₂ (KisinModule σ E) (ModuleCat S))

@[simp]
theorem braiding_inv_hom (M N : KisinModule σ E) :
    (β_ M N).inv.hom = (TensorProduct.comm S M N).symm.toLinearMap := by
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding, braiding_hom_hom,
    TensorProduct.comm_symm]

/-- Tensoring rank-one Kisin modules multiplies their Frobenius coefficients. The map is
`x ⊗ y ↦ x * y`, with inverse `z ↦ 1 ⊗ z`. -/
def tensorRankOneIso (σ : S →+* S) (c d : S) (hc : ∃ h, c ∣ E ^ h) (hd : ∃ k, d ∣ E ^ k) :
    rankOne σ E c hc ⊗ rankOne σ E d hd ≅ rankOne σ E (c * d) (by
      obtain ⟨h, hc⟩ := hc
      obtain ⟨k, hd⟩ := hd
      exact ⟨h + k, by simpa only [pow_add] using mul_dvd_mul hc hd⟩) := by
  refine isoMk (TensorProduct.lid S S) fun x ↦ ?_
  -- The carriers of rank-one modules are definitionally `S`.
  have h (x : S ⊗[S] S) :
      TensorProduct.lid S S
        (TensorProduct.map (c • σ.toSemilinearMap) (d • σ.toSemilinearMap) x) =
          (c * d) * σ (TensorProduct.lid S S x) := by
    simpa [smul_eq_mul, mul_assoc] using
      TensorProduct.lid_map (c • σ.toSemilinearMap) (d • σ.toSemilinearMap) x
  exact (congrArg₂ (fun F G : S →ₛₗ[σ] S ↦
    TensorProduct.lid S S (TensorProduct.map F G x))
      (rankOne_frobenius c hc) (rankOne_frobenius d hd)).trans
        ((h x).trans (rankOne_frobenius_apply (c * d) _ _).symm)

@[simp]
theorem tensorRankOneIso_hom_hom (c d : S) (hc : ∃ h, c ∣ E ^ h) (hd : ∃ k, d ∣ E ^ k) :
    (tensorRankOneIso σ c d hc hd).hom.hom = (TensorProduct.lid S S).toLinearMap :=
  isoMk_hom_hom _ _

@[simp]
theorem tensorRankOneIso_inv_hom (c d : S) (hc : ∃ h, c ∣ E ^ h) (hd : ∃ k, d ∣ E ^ k) :
    (tensorRankOneIso σ c d hc hd).inv.hom = (TensorProduct.lid S S).symm.toLinearMap :=
  isoMk_inv_hom _ _

/-- The rank-one tensor identification multiplies the coordinates. -/
@[simp↓]
theorem tensorRankOneIso_hom_hom_tmul (c d : S) (hc : ∃ h, c ∣ E ^ h) (hd : ∃ k, d ∣ E ^ k)
    (x y : S) :
    (tensorRankOneIso σ c d hc hd).hom.hom (x ⊗ₜ y) = x * y := by
  rw [tensorRankOneIso_hom_hom]
  exact TensorProduct.lid_tmul y x

/-- The inverse rank-one tensor identification sends `z` to `1 ⊗ z`. -/
@[simp↓]
theorem tensorRankOneIso_inv_hom_apply (c d : S) (hc : ∃ h, c ∣ E ^ h) (hd : ∃ k, d ∣ E ^ k)
    (z : S) : (tensorRankOneIso σ c d hc hd).inv.hom z = (1 : S) ⊗ₜ[S] z := by
  rw [tensorRankOneIso_inv_hom]
  exact TensorProduct.lid_symm_apply z

end TauCeti.KisinModule
