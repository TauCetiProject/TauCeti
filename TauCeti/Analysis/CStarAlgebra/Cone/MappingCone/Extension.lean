/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.MappingCone.Basic
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic
import TauCeti.Algebra.Algebra.Unitization.Matrix
import TauCeti.Analysis.CStarAlgebra.ContinuousMap.ZeroAtInfty

/-!
# The mapping cone of the first map of an extension

Let `φ : A → B` and `ψ : B → C` be `⋆`-homomorphisms of C⋆-algebras with `ψ ∘ φ = 0`. For an
element `(a, f)` of the mapping cone `C_φ` the path `ψ ∘ f` ends at `ψ (φ a) = 0`, so it is an
element of the suspension of `C`. This defines a `⋆`-homomorphism
`TauCeti.CStarMappingCone.toSuspension : C_φ → SC`, `(a, f) ↦ ψ ∘ f`. Its composite with the
inclusion `SB → C_φ` is the suspension of `ψ`.

If `ψ` is surjective, then so is `toSuspension`, and if `A → B → C` is exact at `B`, then the kernel
of `toSuspension` is the image of the mapping cone of the identity of `A`. So an extension
`0 → A → B → C → 0` gives an extension `0 → C_id → C_φ → SC → 0` with contractible ideal, and `C_φ`
is a model of `SC` which also maps to `A`, by `(a, f) ↦ a`. This is how the boundary map
`K₀(C) → K₁(A)` of the extension is compared with Bott periodicity.

An invertible matrix over the unitization of `C_φ` with scalar part `1` consists of an invertible
matrix over `A⁺` and a path of invertible matrices over `B⁺` with scalar part `1`, which leads from
`1` to its image. `TauCeti.CStarMappingCone.exists_units_map_eq` constructs it from these data.

## Main declarations

* `TauCeti.CStarMappingCone.toSuspension`: the `⋆`-homomorphism `(a, f) ↦ ψ ∘ f`.
* `TauCeti.CStarMappingCone.toSuspension_comp_inr`, `toSuspension_comp_map`: its composite with the
  inclusion of `SB`, and its naturality.
* `TauCeti.CStarMappingCone.map_injective`, `toSuspension_surjective`, `exact_map_toSuspension`:
  the extension `0 → C_id → C_φ → SC → 0`.
* `TauCeti.CStarMappingCone.eval`: the evaluation `(a, f) ↦ f t`.
* `TauCeti.CStarMappingCone.exists_units_map_eq`: invertible matrices over `C_φ⁺` from paths.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, second edition, Mathematical Sciences Research
  Institute Publications 5, Cambridge University Press (1998), Section 19.4 and Theorem 9.3.1.
-/

public section

noncomputable section

open Matrix Set unitInterval
open scoped CStarAlgebra

namespace TauCeti

namespace CStarMappingCone

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- The homomorphism of mapping cones induced by injective homomorphisms is injective. -/
theorem map_injective {D : Type*} [NonUnitalCStarAlgebra D] {φ : A →⋆ₙₐ[ℂ] B} {ψ : C →⋆ₙₐ[ℂ] D}
    {α : A →⋆ₙₐ[ℂ] C} {β : B →⋆ₙₐ[ℂ] D} (h : ψ.comp α = β.comp φ) (hα : Function.Injective α)
    (hβ : Function.Injective β) : Function.Injective (map α β h) := fun x y hxy ↦ by
  refine CStarPullback.ext (hα ?_) (ZeroAtInftyContinuousMap.ext fun t ↦ hβ ?_)
  · simpa using congrArg (·.fst) hxy
  · simpa using DFunLike.congr_fun (congrArg (·.snd) hxy) t

section ToSuspension

variable (φ : A →⋆ₙₐ[ℂ] B) (ψ : B →⋆ₙₐ[ℂ] C) (h : ψ.comp φ = 0)

/-- For `ψ ∘ φ = 0`, the `⋆`-homomorphism `(a, f) ↦ ψ ∘ f` from the mapping cone of `φ : A → B` to
the suspension of the target of `ψ : B → C`. -/
def toSuspension : CStarMappingCone φ →⋆ₙₐ[ℂ] CStarSuspension C :=
  (NonUnitalStarAlgHom.snd ℂ A (CStarSuspension C)).comp
    ((zeroEquivProd A C).toNonUnitalStarAlgHom.comp
      (map (.id ℂ A) ψ (by ext a; simpa using (DFunLike.congr_fun h a).symm)))

@[simp]
theorem toSuspension_apply (x : CStarMappingCone φ) (t : Ioo (0 : ℝ) 1) :
    toSuspension φ ψ h x t = ψ (x.snd (Set.inclusion Ioo_subset_Ioc_self t)) := by
  simp [toSuspension]

/-- In the cone of `C`, the suspension element `ψ ∘ f` is the image of the cone element `f`. -/
@[simp]
theorem toCone_toSuspension (x : CStarMappingCone φ) :
    CStarSuspension.toCone (toSuspension φ ψ h x) = CStarCone.map ψ x.snd := by
  have h0 : CStarCone.map ψ x.snd 1 = 0 := by
    rw [CStarCone.map_apply, ← apply_fst_eq]
    exact DFunLike.congr_fun h x.fst
  rw [← CStarSuspension.toCone_ofCone _ h0]
  congr 1
  ext t
  simp

/-- On the suspension of `B`, included in the mapping cone by `g ↦ (0, g)`, the homomorphism
`toSuspension` is the suspension of `ψ`. -/
@[simp]
theorem toSuspension_comp_inr :
    (toSuspension φ ψ h).comp (inr φ) = CStarSuspension.map ψ := by
  ext g t
  simp

/-- `toSuspension` is natural for commuting diagrams with rows `A → B → C` and `A' → B' → C'`. -/
theorem toSuspension_comp_map {A' B' C' : Type*} [NonUnitalCStarAlgebra A']
    [NonUnitalCStarAlgebra B'] [NonUnitalCStarAlgebra C'] {φ' : A' →⋆ₙₐ[ℂ] B'}
    {ψ' : B' →⋆ₙₐ[ℂ] C'} (h' : ψ'.comp φ' = 0) (α : A →⋆ₙₐ[ℂ] A') (β : B →⋆ₙₐ[ℂ] B')
    (γ : C →⋆ₙₐ[ℂ] C') (hφ : φ'.comp α = β.comp φ) (hψ : ψ'.comp β = γ.comp ψ) :
    (toSuspension φ' ψ' h').comp (map α β hφ) =
      (CStarSuspension.map γ).comp (toSuspension φ ψ h) := by
  ext x t
  simpa using DFunLike.congr_fun hψ _

variable {φ ψ}

/-- If `ψ : B → C` is surjective, then `(a, f) ↦ ψ ∘ f` maps the mapping cone of `φ : A → B` onto
the suspension of `C`. Already its restriction to the suspension of `B` is surjective. -/
theorem toSuspension_surjective (hψ : Function.Surjective ψ) :
    Function.Surjective (toSuspension φ ψ h) := fun g ↦ by
  obtain ⟨f, rfl⟩ := ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom_surjective _ hψ g
  exact ⟨inr φ f, (DFunLike.congr_fun (toSuspension_comp_inr φ ψ h) f).trans (by ext t; simp)⟩

/-- If `A → B → C` is exact at `B`, then the kernel of `(a, f) ↦ ψ ∘ f` on the mapping cone of
`φ : A → B` is the image of the mapping cone of the identity of `A`, which is contractible. -/
theorem exact_map_toSuspension (hφψ : Function.Exact φ ψ) :
    Function.Exact (map (φ := .id ℂ A) (ψ := φ) (.id ℂ A) φ rfl)
      (toSuspension φ ψ (NonUnitalStarAlgHom.ext hφψ.apply_apply_eq_zero)) := fun x ↦ by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hx' : CStarCone.map ψ x.snd = 0 := by
      rw [← toCone_toSuspension φ ψ (NonUnitalStarAlgHom.ext hφψ.apply_apply_eq_zero), hx, map_zero]
    obtain ⟨g, hg⟩ := (ZeroAtInftyContinuousMap.exact_compLeftNonUnitalStarAlgHom _ hφψ x.snd).1
      (by ext t; simpa using DFunLike.congr_fun hx' t)
    have hg' (t : Ioc (0 : ℝ) 1) : φ (g t) = x.snd t := by simpa using DFunLike.congr_fun hg t
    -- `g` lifts the path of `x`; correct its endpoint by a path in the kernel of `φ`.
    refine ⟨(idEquivCone A).symm g + sectionCLM (.id ℂ A) (x.fst - g 1), CStarPullback.ext ?_ ?_⟩
    · simp
    · ext t
      simp [hg', apply_fst_eq x, map_real_smul φ (map_continuous φ)]
  · rintro ⟨y, rfl⟩
    ext t
    simpa using hφψ.apply_apply_eq_zero _

end ToSuspension

section Units

variable {φ : A →⋆ₙₐ[ℂ] B} {n : Type*} [DecidableEq n]

variable (φ) in
/-- The homomorphism `(a, f) ↦ f t` from the mapping cone of `φ : A → B` to `B`. -/
def eval (t : Ioc (0 : ℝ) 1) : CStarMappingCone φ →⋆ₙₐ[ℂ] B :=
  (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ B t).comp
    (CStarPullback.sndHom φ CStarCone.evalOne)

@[simp]
theorem eval_apply (t : Ioc (0 : ℝ) 1) (x : CStarMappingCone φ) : eval φ t x = x.snd t := by
  simp [eval]

/-- Matrices over the unitization of a mapping cone are equal when their images over `A⁺` and all
their values over `B⁺` are equal. -/
theorem matrix_unitization_ext {l m : Type*} {M N : Matrix l m (Unitization ℂ (CStarMappingCone φ))}
    (h : M.map (Unitization.starMap (CStarPullback.fstHom φ CStarCone.evalOne)) =
      N.map (Unitization.starMap (CStarPullback.fstHom φ CStarCone.evalOne)))
    (h' : ∀ t, M.map (Unitization.starMap (eval φ t)) = N.map (Unitization.starMap (eval φ t))) :
    M = N := by
  refine Matrix.ext fun i j ↦ Unitization.ext ?_ (CStarPullback.ext ?_ ?_)
  · simpa using congrArg (·.fst) (congr_fun₂ h i j)
  · simpa using congrArg (·.snd) (congr_fun₂ h i j)
  · ext t
    simpa using congrArg (·.snd) (congr_fun₂ (h' t) i j)

/-- A path of matrices over `B⁺` with scalar part `1`, starting at `1` and ending at the image of a
matrix `M` over `A⁺`, comes from a matrix over the unitization of the mapping cone. -/
private theorem exists_map_eq {M : Matrix n n (Unitization ℂ A)}
    (γ : C(I, Matrix n n (Unitization ℂ B))) (h0 : γ 0 = 1)
    (hγ : ∀ t, (γ t).map (fun x ↦ x.fst) = 1)
    (h1 : γ 1 = M.map (Unitization.starMap φ)) :
    ∃ W : Matrix n n (Unitization ℂ (CStarMappingCone φ)),
      W.map (Unitization.starMap (CStarPullback.fstHom φ CStarCone.evalOne)) = M ∧
        ∀ t, W.map (Unitization.starMap (eval φ t)) = γ (Set.inclusion Ioc_subset_Icc_self t) := by
  let f (i j : n) : CStarCone B := CStarCone.ofUnitIntervalMap
    ⟨fun t ↦ (γ t i j).snd, Unitization.continuous_snd.comp
      ((map_continuous γ).matrix_elem i j)⟩ (by
        rw [ContinuousMap.coe_mk, h0]
        exact congr_fun₂ Matrix.map_snd_one i j)
  have hf (i j : n) (t : Ioc (0 : ℝ) 1) :
      f i j t = (γ (Set.inclusion Ioc_subset_Icc_self t) i j).snd := by simp [f]
  have hM : M.map (fun x ↦ x.fst) = 1 := by
    rw [← hγ 1, h1]
    ext i j
    simp
  let W : Matrix n n (CStarMappingCone φ) := .of fun i j ↦
    CStarPullback.mk φ CStarCone.evalOne (M i j).snd (f i j) (by
      rw [CStarCone.evalOne_apply, hf]
      simp [h1])
  refine ⟨1 + W.map (↑), ?_, fun t ↦ ?_⟩
  · conv_rhs => rw [← Matrix.one_add_map_inr_map_snd hM]
    ext i j : 1
    simp [W, Matrix.one_apply, apply_ite]
  · conv_rhs => rw [← Matrix.one_add_map_inr_map_snd (hγ _)]
    ext i j : 1
    simp [W, hf, Matrix.one_apply, apply_ite]

/-- **Invertible matrices over a mapping cone.** Let `u` be an invertible matrix over `A⁺`, and let
`γ` be a path of invertible matrices over `B⁺` with scalar part `1`, starting at `1` and ending at
the image of `u` under `φ : A → B`. Then there is an invertible matrix over the unitization of the
mapping cone of `φ` with image `u` over `A⁺` and with value `γ t` at every `t`. -/
theorem exists_units_map_eq [Fintype n] {u : GL n (Unitization ℂ A)}
    (γ : C(I, GL n (Unitization ℂ B)))
    (h0 : γ 0 = 1) (hγ : ∀ t, γ t ∈ unitizationGLFstOne ℂ B n)
    (h1 : (γ 1 : Matrix n n (Unitization ℂ B)) =
      (u : Matrix n n (Unitization ℂ A)).map (Unitization.starMap φ)) :
    ∃ w : GL n (Unitization ℂ (CStarMappingCone φ)),
      (w : Matrix n n (Unitization ℂ (CStarMappingCone φ))).map
          (Unitization.starMap (CStarPullback.fstHom φ CStarCone.evalOne)) = u ∧
        ∀ t, (w : Matrix n n (Unitization ℂ (CStarMappingCone φ))).map
          (Unitization.starMap (eval φ t)) = γ (Set.inclusion Ioc_subset_Icc_self t) := by
  have hfst {g : GL n (Unitization ℂ B)} (hg : g ∈ unitizationGLFstOne ℂ B n) :
      g.val.map (fun x ↦ x.fst) = 1 := by
    simpa using congrArg Units.val (mem_unitizationGLFstOne_iff_unitizationGLFst.1 hg)
  have h1' : Units.map ((Unitization.starMap φ : Unitization ℂ A →+* Unitization ℂ B).mapMatrix
      (m := n)).toMonoidHom u = γ 1 := Units.ext (by simpa using h1.symm)
  obtain ⟨W, hW, hWt⟩ := exists_map_eq (M := u.val) ⟨fun t ↦ (γ t).val, by fun_prop⟩
    (by simp [h0]) (fun t ↦ hfst (hγ t)) h1
  obtain ⟨V, hV, hVt⟩ := exists_map_eq (M := u⁻¹.val) (φ := φ) ⟨fun t ↦ (γ t)⁻¹.val, by fun_prop⟩
    (by simp [h0]) (fun t ↦ hfst (inv_mem (hγ t))) (by simp [← h1', ← map_inv])
  refine ⟨⟨W, V, matrix_unitization_ext ?_ fun t ↦ ?_, matrix_unitization_ext ?_ fun t ↦ ?_⟩,
    hW, hWt⟩
  all_goals simp only [Matrix.map_mul, hW, hV, hWt, hVt, ContinuousMap.coe_mk, Units.mul_inv,
    Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]

end Units

end CStarMappingCone

end TauCeti
