/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# The graded module of a family of orthogonal idempotents

Let `B` be an algebra over a commutative ring `R`, not necessarily with a unit, and let `e μ` be
orthogonal idempotents of `B`, indexed by a type `X`. The sum of the right ideals `e μ B` is direct.
It is an `R`-module graded by `X`, on which `B` acts from the right. This file constructs
homomorphisms from an algebra `A` to the endomorphisms of this module, from elements of `B` that
stand for `u (e μ)` with `u` in `A`.

The right ideal `e μ B` is defined as the set of all `x` with `e μ * x = x`, which is the same if
`e μ` is idempotent. The proofs use only that `e μ * e ν = 0` for `μ ≠ ν`.

## Main definitions

* `TauCeti.idempotentPiece R e μ`: the right ideal `e μ B`.
* `TauCeti.idempotentSum R e`: the sum of the `e μ B`.
* `TauCeti.idempotentGrading`: the grading of the sum.
* `TauCeti.idempotentMulRight`: right multiplication on the sum by an element of `B`.

## Main results

* `TauCeti.exists_algHom_end_idempotentSum`: the construction of actions on the sum.
-/

public section

open DirectSum

namespace TauCeti

variable (R : Type*) {X B : Type*} [CommRing R] [NonUnitalRing B] [Module R B]
  [IsScalarTower R B B] [SMulCommClass R B B] (e : X → B)

/-- The right ideal of all `x` with `e μ * x = x`. It is `e μ B` if `e μ` is idempotent. -/
def idempotentPiece (μ : X) : Submodule R B :=
  LinearMap.eqLocus (LinearMap.mulLeft R (e μ)) LinearMap.id

variable {R e}

omit [IsScalarTower R B B] in
theorem mem_idempotentPiece {μ : X} {x : B} : x ∈ idempotentPiece R e μ ↔ e μ * x = x := Iff.rfl

omit [IsScalarTower R B B] in
theorem mul_mem_idempotentPiece {μ : X} {x : B} (hx : x ∈ idempotentPiece R e μ) (b : B) :
    x * b ∈ idempotentPiece R e μ := by
  rw [mem_idempotentPiece] at hx ⊢
  rw [← mul_assoc, hx]

variable [DecidableEq X]

omit [IsScalarTower R B B] in
/-- The sum of the `e μ B` is direct. -/
theorem coeLinearMap_idempotentPiece_injective (hne : ∀ μ ν, μ ≠ ν → e μ * e ν = 0) :
    Function.Injective (DirectSum.coeLinearMap (idempotentPiece R e)) := by
  have h (ν : X) (x : ⨁ μ, idempotentPiece R e μ) :
      e ν * DirectSum.coeLinearMap (idempotentPiece R e) x = x ν := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of μ x =>
      rw [← DirectSum.lof_eq_of R, DirectSum.coeLinearMap_lof, DirectSum.lof_eq_of]
      rcases eq_or_ne μ ν with rfl | hμ
      · rw [DirectSum.of_eq_same]
        exact x.property
      · rw [DirectSum.of_eq_of_ne _ _ _ hμ.symm, ← mem_idempotentPiece.1 x.property, ← mul_assoc,
          hne _ _ hμ.symm, zero_mul, Submodule.coe_zero]
    | add x y hx hy => rw [map_add, mul_add, hx, hy, DirectSum.add_apply, Submodule.coe_add]
  refine fun x y hxy => DFinsupp.ext fun ν => Subtype.ext ?_
  rw [← h ν x, hxy, h ν y]

variable (R e) in
/-- The sum of the right ideals `e μ B`. -/
abbrev idempotentSum : Submodule R B :=
  LinearMap.range (DirectSum.coeLinearMap (idempotentPiece R e))

omit [IsScalarTower R B B] in
theorem idempotentPiece_le_idempotentSum (μ : X) : idempotentPiece R e μ ≤ idempotentSum R e :=
  fun x hx => ⟨DirectSum.lof R X (fun μ => idempotentPiece R e μ) μ ⟨x, hx⟩,
    DirectSum.coeLinearMap_lof ..⟩

variable (hne : ∀ μ ν, μ ≠ ν → e μ * e ν = 0)

variable (R) in
/-- The grading of the sum of the `e μ B` by the index `μ`. -/
noncomputable def idempotentGrading : InternalGrading R (idempotentSum R e) X :=
  .ofRangeCoe _ (coeLinearMap_idempotentPiece_injective hne)

omit [IsScalarTower R B B] in
@[simp]
theorem mem_idempotentGrading_piece {μ : X} {x : idempotentSum R e} :
    x ∈ (idempotentGrading R hne).piece μ ↔ (x : B) ∈ idempotentPiece R e μ :=
  InternalGrading.mem_ofRangeCoe_piece_iff ..

omit [IsScalarTower R B B] in
/-- A linear map has values in a submodule if this holds on every `e μ B`. -/
private theorem apply_mem_of_piece {N : Type*} [AddCommGroup N] [Module R N]
    (f : idempotentSum R e →ₗ[R] N) (S : Submodule R N)
    (h : ∀ μ, ∀ x ∈ (idempotentGrading R hne).piece μ, f x ∈ S) (x : idempotentSum R e) :
    f x ∈ S := by
  classical
  rw [← DirectSum.sum_support_decompose (idempotentGrading R hne).piece x, map_sum]
  exact sum_mem fun μ _ => h μ _ (DirectSum.decompose _ x μ).property

/-- Right multiplication by `b` on the sum of the `e μ B`. -/
def idempotentMulRight (b : B) : idempotentSum R e →ₗ[R] idempotentSum R e :=
  ((LinearMap.mulRight R b).comp (idempotentSum R e).subtype).codRestrict _ fun x =>
    apply_mem_of_piece hne _ _ (fun μ _ hx => idempotentPiece_le_idempotentSum μ
      (mul_mem_idempotentPiece ((mem_idempotentGrading_piece hne).1 hx) b)) x

@[simp]
theorem coe_idempotentMulRight (b : B) (x : idempotentSum R e) :
    (idempotentMulRight hne b x : B) = x * b := (rfl)

theorem idempotentMulRight_mem (b : B) {μ : X} {x : idempotentSum R e}
    (hx : x ∈ (idempotentGrading R hne).piece μ) :
    idempotentMulRight hne b x ∈ (idempotentGrading R hne).piece μ :=
  (mem_idempotentGrading_piece hne).2
    (mul_mem_idempotentPiece ((mem_idempotentGrading_piece hne).1 hx) b)

omit [IsScalarTower R B B] in
/-- The component of `x` of degree `μ` is `e μ * x`. -/
theorem coe_decompose_idempotentGrading (x : idempotentSum R e) (μ : X) :
    ((decompose (idempotentGrading R hne).piece x μ : idempotentSum R e) : B) = e μ * x := by
  have h : (idempotentSum R e).subtype.comp (((idempotentGrading R hne).piece μ).subtype.comp
      ((DirectSum.component R X _ μ).comp
        (decomposeLinearEquiv (idempotentGrading R hne).piece).toLinearMap)) =
      (LinearMap.mulLeft R (e μ)).comp (idempotentSum R e).subtype := by
    refine (idempotentGrading R hne).linearMap_ext fun ν x hx => ?_
    change ((decompose (idempotentGrading R hne).piece x μ : idempotentSum R e) : B) = e μ * x
    rcases eq_or_ne ν μ with rfl | hν
    · rw [decompose_of_mem_same _ hx]
      exact (mem_idempotentPiece.1 ((mem_idempotentGrading_piece hne).1 hx)).symm
    · rw [decompose_of_mem_ne _ hx hν,
        ← mem_idempotentPiece.1 ((mem_idempotentGrading_piece hne).1 hx), ← mul_assoc,
        hne _ _ hν.symm, zero_mul, Submodule.coe_zero]
  exact LinearMap.congr_fun h x

/-! ### Actions on the sum -/

/-- An additive property of the elements of an algebra holds if it holds for `1` and is preserved by
right multiplication with generators. -/
private theorem right_induction {A I : Type*} [Ring A] [Algebra R A] {a : I → A}
    (ha : Algebra.adjoin R (Set.range a) = ⊤) {p : A → Prop} (one : p 1)
    (mul : ∀ u k, p u → p (u * a k)) (add : ∀ u w, p u → p w → p (u + w))
    (smul : ∀ (r : R) u, p u → p (r • u)) (u : A) : p u := by
  have hu : u ∈ Submodule.span R (Submonoid.closure (Set.range a) : Set A) := by
    rw [← Algebra.adjoin_eq_span, ha]
    exact Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem u hu =>
    induction hu using Submonoid.closure_induction_right with
    | one => exact one
    | mul_right u _ y hy h =>
      obtain ⟨k, rfl⟩ := hy
      exact mul u k h
  | zero => simpa using smul 0 1 one
  | add u w _ _ h h' => exact add u w h h'
  | smul r u _ h => exact smul r u h

/-- The map that is left multiplication by `c μ` on `e μ B`. -/
private noncomputable def sumMulLeft (c : X → B) : idempotentSum R e →ₗ[R] B :=
  DirectSum.toModule R X B (fun μ => (LinearMap.mulLeft R (c μ)).comp
    ((idempotentSum R e).subtype.comp ((idempotentGrading R hne).piece μ).subtype)) ∘ₗ
      (decomposeLinearEquiv (idempotentGrading R hne).piece).toLinearMap

omit [IsScalarTower R B B] in
private theorem sumMulLeft_apply_of_mem (c : X → B) {μ : X} {x : idempotentSum R e}
    (hx : x ∈ (idempotentGrading R hne).piece μ) : sumMulLeft hne c x = c μ * x := by
  lift x to (idempotentGrading R hne).piece μ using hx
  rw [sumMulLeft, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply,
    decompose_coe]
  exact DirectSum.toModule_lof (M := fun μ => (idempotentGrading R hne).piece μ) R μ x

omit [IsScalarTower R B B] [SMulCommClass R B B] in
/-- A linear family of maps `L u : S → B`, for `u` in an algebra `A` with generators `a k`, such
that `L 1` is the inclusion and `L (u a_k) = L u ∘ σ_k`, is an action of `A` on `S`. -/
private theorem exists_algHom_end_of_mul_right {A I : Type*} [Ring A] [Algebra R A] {a : I → A}
    (ha : Algebra.adjoin R (Set.range a) = ⊤) {S : Submodule R B} (L : A →ₗ[R] S →ₗ[R] B)
    (σ : I → S →ₗ[R] S) (hone : L 1 = S.subtype)
    (hmul : ∀ u k, L (u * a k) = (L u).comp (σ k)) :
    ∃ ρ : A →ₐ[R] Module.End R S, ∀ u x, (ρ u x : B) = L u x := by
  have hmem (u : A) : ∀ x, L u x ∈ S := by
    refine right_induction ha (p := fun u => ∀ x, L u x ∈ S) ?_
      (fun u k h x => ?_) (fun u w h h' x => ?_) (fun r u h x => ?_) u
    · rw [hone]; exact fun x => x.property
    · rw [hmul]; exact h _
    · rw [map_add]; exact add_mem (h x) (h' x)
    · rw [map_smul]; exact Submodule.smul_mem _ _ (h x)
  let ρ (u : A) : Module.End R S := (L u).codRestrict _ (hmem u)
  have hone' (x : S) : ρ 1 x = x := Subtype.ext (LinearMap.congr_fun hone x)
  have hmul' (u : A) (k : I) (x : S) : ρ (u * a k) x = ρ u (σ k x) :=
    Subtype.ext (LinearMap.congr_fun (hmul u k) x)
  have hadd (u w : A) : ρ (u + w) = ρ u + ρ w :=
    LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (map_add L u w) x)
  have hsmul (r : R) (u : A) : ρ (r • u) = r • ρ u :=
    LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (map_smul L r u) x)
  have hρ (u w : A) : ρ (u * w) = ρ u * ρ w := by
    refine LinearMap.ext fun x => ?_
    change ρ (u * w) x = ρ u (ρ w x)
    revert u x
    refine right_induction ha (p := fun w => ∀ u x, ρ (u * w) x = ρ u (ρ w x))
      (fun u x => ?_) (fun w k h u x => ?_) (fun w w' h h' u x => ?_)
      (fun r w h u x => ?_) w
    · rw [mul_one, hone']
    · rw [← mul_assoc, hmul', h, hmul']
    · rw [mul_add, hadd, hadd, LinearMap.add_apply, h, h', LinearMap.add_apply, map_add]
    · rw [mul_smul_comm, hsmul, hsmul, LinearMap.smul_apply, h, LinearMap.smul_apply, map_smul]
  exact ⟨AlgHom.ofLinearMap { toFun := ρ, map_add' := hadd, map_smul' := hsmul }
    (LinearMap.ext hone') hρ, fun u x => rfl⟩

/-- **Actions on the sum of the `e μ B`.** Let `A` be an `R`-algebra with generators `a k`, and let
the elements `P μ u` of `B`, linear in `u ∈ A`, satisfy `P μ 1 = e μ` and
`P μ (u a_k) = P (μ + d_k) u * P μ a_k`. Then `A` acts on the sum of the `e μ B` such that `u` acts
on `e μ B` as left multiplication by `P μ u`, and `a k` maps `e μ B` to `e (μ + d_k) B`. -/
theorem exists_algHom_end_idempotentSum [Add X] {A I : Type*} [Ring A] [Algebra R A] {a : I → A}
    (ha : Algebra.adjoin R (Set.range a) = ⊤) (d : I → X) (P : X → A →ₗ[R] B)
    (hone : ∀ μ, P μ 1 = e μ) (hmul : ∀ μ u k, P μ (u * a k) = P (μ + d k) u * P μ (a k)) :
    ∃ ρ : A →ₐ[R] Module.End R (idempotentSum R e),
      (∀ k μ, ∀ x ∈ (idempotentGrading R hne).piece μ,
        ρ (a k) x ∈ (idempotentGrading R hne).piece (μ + d k)) ∧
      ∀ u μ, ∀ x ∈ (idempotentGrading R hne).piece μ, (ρ u x : B) = P μ u * x := by
  have hleft (μ : X) (k : I) : e (μ + d k) * P μ (a k) = P μ (a k) := by
    rw [← hone, ← hmul, one_mul]
  let G := idempotentGrading R hne
  have hL (u : A) {μ : X} {x : idempotentSum R e} (hx : x ∈ G.piece μ) :
      sumMulLeft hne (fun μ => P μ u) x = P μ u * x := sumMulLeft_apply_of_mem hne _ hx
  let L : A →ₗ[R] idempotentSum R e →ₗ[R] B :=
    { toFun := fun u => sumMulLeft hne fun μ => P μ u
      map_add' := fun u w => G.linearMap_ext fun μ x hx => by
        rw [hL _ hx, LinearMap.add_apply, hL _ hx, hL _ hx, map_add, add_mul]
      map_smul' := fun r u => G.linearMap_ext fun μ x hx => by
        rw [hL _ hx, RingHom.id_apply, LinearMap.smul_apply, hL _ hx, map_smul, smul_mul_assoc] }
  have hgen (k : I) {μ : X} {x : idempotentSum R e} (hx : x ∈ G.piece μ) :
      L (a k) x ∈ idempotentPiece R e (μ + d k) := by
    change sumMulLeft hne (fun μ => P μ (a k)) x ∈ _
    rw [hL _ hx, mem_idempotentPiece, ← mul_assoc, hleft]
  let σ (k : I) : idempotentSum R e →ₗ[R] idempotentSum R e :=
    (L (a k)).codRestrict _ (apply_mem_of_piece hne _ _ fun μ x hx =>
      idempotentPiece_le_idempotentSum _ (hgen k hx))
  have hσ (k : I) {μ : X} {x : idempotentSum R e} (hx : x ∈ G.piece μ) :
      σ k x ∈ G.piece (μ + d k) := (mem_idempotentGrading_piece hne).2 (hgen k hx)
  obtain ⟨ρ, hρ⟩ := exists_algHom_end_of_mul_right ha L σ
    (G.linearMap_ext fun μ x hx => (hL 1 hx).trans <| by
      rw [hone]
      exact (mem_idempotentGrading_piece hne).1 hx)
    (fun u k => G.linearMap_ext fun μ x hx => (hL (u * a k) hx).trans <| by
      rw [hmul, mul_assoc, ← hL (a k) hx]
      exact (hL u (hσ k hx)).symm)
  refine ⟨ρ, fun k μ x hx => ?_, fun u μ x hx => (hρ u x).trans (hL u hx)⟩
  have h : ρ (a k) x = σ k x := Subtype.ext (hρ (a k) x)
  rw [h]
  exact hσ k hx

end TauCeti
