/-
Copyright (c) 2026 The Tau Ceti contributors and Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Fedor K. Popov, Leonardo Rastelli
-/
module

public import TauCeti.Algebra.Vertex.Module.IntertwiningOperator
public import TauCeti.Algebra.Vertex.Module.Ordinary.Pullback

/-!
# Conformal pullback of intertwining operators

Coefficient transport along a conformal morphism uses the actual pulled-back
actions. Surjectivity permits reconstruction of the full Jacobi identity
for the original states. Three all-mode module isomorphisms then give the
coefficientwise comparison across the conformal state algebras.

The mode formulas follow Popov and Rastelli's Lean_VOA, in particular
`FusionUnit.lean` (Apache 2.0), retaining the source Claude disclosure.
See Huang–Lepowsky–Zhang I, Remark 1.4, for the full FHL Jacobi convention.
-/

public section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator

variable {K V W M N P : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup P] [Module K P]
  {A : VertexOperatorAlgebraAxioms K V} {A' : VertexOperatorAlgebraAxioms K W}
  {B : A'.WeakModule M} {C : A'.WeakModule N} {D : A'.WeakModule P}
  {f : A.Hom A'.toFormalVertexAxioms}

/-- Restrict every Jacobi coefficient along the state map. -/
def conformalPullback (hf : f A.conformalVector = A'.conformalVector)
    (Y : IntertwiningOperator B C D) :
    IntertwiningOperator (B.pullback f) (C.pullback f) (D.pullback f) where
  mode := Y.mode
  exists_forall_mode_add_eq_zero := Y.exists_forall_mode_add_eq_zero
  mode_L_neg_one r x y := by
    simpa only [B.L_pullback hf] using Y.mode_L_neg_one r x y
  jacobi a x y m n r := by
    simpa only [pullback_field, LinearMap.comp_apply, FormalVertexAxioms.Hom.coe_toLinearMap]
      using Y.jacobi (f a) x y m n r

/-- Recover all-state Jacobi from the restricted identity using surjectivity. -/
def ofConformalPullback (hf : f A.conformalVector = A'.conformalVector)
    (hsurj : Function.Surjective f)
    (Y : IntertwiningOperator (B.pullback f) (C.pullback f) (D.pullback f)) :
    IntertwiningOperator B C D where
  mode := Y.mode
  exists_forall_mode_add_eq_zero := Y.exists_forall_mode_add_eq_zero
  mode_L_neg_one r x y := by
    simpa only [B.L_pullback hf] using Y.mode_L_neg_one r x y
  jacobi a x y m n r := by
    obtain ⟨u, rfl⟩ := hsurj a
    simpa only [pullback_field, LinearMap.comp_apply, FormalVertexAxioms.Hom.coe_toLinearMap]
      using Y.jacobi u x y m n r

/-- Under a conformal surjection pullback is an equivalence of the full coefficient spaces. -/
def conformalPullbackLinearEquiv (hf : f A.conformalVector = A'.conformalVector)
    (hsurj : Function.Surjective f) :
    IntertwiningOperator B C D ≃ₗ[K]
      IntertwiningOperator (B.pullback f) (C.pullback f) (D.pullback f) where
  toFun := conformalPullback hf
  invFun := ofConformalPullback hf hsurj
  left_inv _ := mode_injective rfl
  right_inv _ := mode_injective rfl
  map_add' Y Z := mode_injective (by simp [conformalPullback])
  map_smul' c Y := mode_injective (by simp [conformalPullback])

/-- Restriction preserves the entire coefficient family. -/
@[simp]
theorem mode_conformalPullback
    (hf : f A.conformalVector = A'.conformalVector)
    (Y : IntertwiningOperator B C D) : (Y.conformalPullback hf).mode = Y.mode := by
  rw [conformalPullback]

/-- Reconstructing the original Jacobi proof preserves the entire coefficient family. -/
@[simp]
theorem mode_ofConformalPullback
    (hf : f A.conformalVector = A'.conformalVector) (hsurj : Function.Surjective f)
    (Y : IntertwiningOperator (B.pullback f) (C.pullback f) (D.pullback f)) :
    (Y.ofConformalPullback hf hsurj).mode = Y.mode := by
  rw [ofConformalPullback]

section Natural

variable {M' N' P' : Type*} [AddCommGroup M'] [Module K M']
  [AddCommGroup N'] [Module K N'] [AddCommGroup P'] [Module K P']
  {B' : A'.WeakModule M'} {C' : A'.WeakModule N'} {D' : A'.WeakModule P'}

/-- Pullback commutes with precomposition in both inputs and postcomposition in the output. -/
theorem conformalPullback_map (hf : f A.conformalVector = A'.conformalVector)
    (Y : IntertwiningOperator B C D) (g : Hom B' B) (h : Hom C' C) (k : Hom D D') :
    (Y.map g h k).conformalPullback hf =
      (Y.conformalPullback hf).map (g.pullback f) (h.pullback f) (k.pullback f) := by
  apply mode_injective
  exact funext fun r ↦ LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by simp

end Natural

/-- Intertwiners on propositionally equal module structures compare by their full modes. -/
private theorem heq_of_mode_eq {A₀ : VertexOperatorAlgebraAxioms K V}
    {B₀ B₁ : A₀.WeakModule M} {C₀ C₁ : A₀.WeakModule N} {D₀ D₁ : A₀.WeakModule P}
    (hB : B₀ = B₁) (hC : C₀ = C₁) (hD : D₀ = D₁)
    {Y : IntertwiningOperator B₀ C₀ D₀} {Z : IntertwiningOperator B₁ C₁ D₁}
    (h : Y.mode = Z.mode) : HEq Y Z := by
  subst B₁ C₁ D₁
  exact heq_of_eq (mode_injective h)

/-- Pullback along the identity leaves the operator unchanged after identifying the actions. -/
theorem conformalPullback_id (Y : IntertwiningOperator B C D) :
    HEq (Y.conformalPullback (FormalVertexAxioms.Hom.id_apply _ _)) Y :=
  heq_of_mode_eq B.pullback_id C.pullback_id D.pullback_id (mode_conformalPullback _ Y)

/-- Iterated pullback agrees with pullback along the composite after identifying the actions. -/
theorem conformalPullback_comp {U : Type*} [AddCommGroup U] [Module K U]
    {A₀ : VertexOperatorAlgebraAxioms K U} {g : A₀.Hom A.toFormalVertexAxioms}
    (hf : f A.conformalVector = A'.conformalVector)
    (hg : g A₀.conformalVector = A.conformalVector)
    (Y : IntertwiningOperator B C D) :
    HEq ((Y.conformalPullback hf).conformalPullback hg)
      (Y.conformalPullback (show (f.comp g) A₀.conformalVector = A'.conformalVector by
        rw [FormalVertexAxioms.Hom.comp_apply, hg, hf])) :=
  heq_of_mode_eq (B.pullback_comp f g) (C.pullback_comp f g) (D.pullback_comp f g) (by simp)

section Equivalence

variable {M' N' P' : Type*} [AddCommGroup M'] [Module K M']
  [AddCommGroup N'] [Module K N'] [AddCommGroup P'] [Module K P']
  {A₀ : VertexOperatorAlgebraAxioms K V}
  {X : A₀.WeakModule M} {Y : A₀.WeakModule N} {Z : A₀.WeakModule P}
  {X' : A₀.WeakModule M'} {Y' : A₀.WeakModule N'} {Z' : A₀.WeakModule P'}

/-- Transport in both inputs and the output along all-mode linear isomorphisms. -/
def mapLinearEquiv
    (p : Hom X X') (q : Hom Y Y') (r : Hom Z Z')
    (ep : M ≃ₗ[K] M') (eq : N ≃ₗ[K] N') (er : P ≃ₗ[K] P')
    (hp : ep.toLinearMap = p.toLinearMap)
    (hq : eq.toLinearMap = q.toLinearMap)
    (hr : er.toLinearMap = r.toLinearMap) :
    IntertwiningOperator X Y Z ≃ₗ[K] IntertwiningOperator X' Y' Z' where
  toFun I := I.map (p.symmOfLinearEquiv ep hp) (q.symmOfLinearEquiv eq hq) r
  invFun I := I.map p q (r.symmOfLinearEquiv er hr)
  left_inv I := by
    dsimp only
    rw [map_map, Hom.symmOfLinearEquiv_comp, Hom.symmOfLinearEquiv_comp,
      Hom.symmOfLinearEquiv_comp, map_id]
  right_inv I := by
    dsimp only
    rw [map_map, Hom.comp_symmOfLinearEquiv, Hom.comp_symmOfLinearEquiv,
      Hom.comp_symmOfLinearEquiv, map_id]
  map_add' I J := IntertwiningOperator.map_add I J _ _ _
  map_smul' c I := IntertwiningOperator.map_smul c I _ _ _

/-- In the forward direction, the inverse input maps and the forward output map act at every mode. -/
theorem mode_mapLinearEquiv
    (p : Hom X X') (q : Hom Y Y') (r : Hom Z Z')
    (ep : M ≃ₗ[K] M') (eq : N ≃ₗ[K] N') (er : P ≃ₗ[K] P')
    (hp : ep.toLinearMap = p.toLinearMap)
    (hq : eq.toLinearMap = q.toLinearMap)
    (hr : er.toLinearMap = r.toLinearMap)
    (I : IntertwiningOperator X Y Z) (n : K) (a : M') (b : N') :
    (mapLinearEquiv p q r ep eq er hp hq hr I).mode n a b =
      er (I.mode n (ep.symm a) (eq.symm b)) := by
  change (I.map _ _ r).mode n a b = _
  rw [mode_map_apply, Hom.symmOfLinearEquiv_apply, Hom.symmOfLinearEquiv_apply]
  exact congrArg (fun l : P →ₗ[K] P' => l _) hr.symm

/-- The identity isomorphisms in all three slots act as the identity on operators. -/
theorem mapLinearEquiv_id (I : IntertwiningOperator X Y Z) :
    mapLinearEquiv (Hom.id X) (Hom.id Y) (Hom.id Z)
      (LinearEquiv.refl K M) (LinearEquiv.refl K N) (LinearEquiv.refl K P)
      (by rw [Hom.toLinearMap_id]; rfl)
      (by rw [Hom.toLinearMap_id]; rfl)
      (by rw [Hom.toLinearMap_id]; rfl) I = I := by
  apply mode_injective
  exact funext fun n ↦ LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by
    rw [mode_mapLinearEquiv]
    rfl

variable {M'' N'' P'' : Type*} [AddCommGroup M''] [Module K M'']
  [AddCommGroup N''] [Module K N''] [AddCommGroup P''] [Module K P'']
  {X'' : A₀.WeakModule M''} {Y'' : A₀.WeakModule N''} {Z'' : A₀.WeakModule P''}

/-- Successive transports agree with transport along the three composite isomorphisms. -/
theorem mapLinearEquiv_comp
    (p : Hom X X') (q : Hom Y Y') (r : Hom Z Z')
    (p' : Hom X' X'') (q' : Hom Y' Y'') (r' : Hom Z' Z'')
    (ep : M ≃ₗ[K] M') (eq : N ≃ₗ[K] N') (er : P ≃ₗ[K] P')
    (ep' : M' ≃ₗ[K] M'') (eq' : N' ≃ₗ[K] N'') (er' : P' ≃ₗ[K] P'')
    (hp : ep.toLinearMap = p.toLinearMap)
    (hq : eq.toLinearMap = q.toLinearMap)
    (hr : er.toLinearMap = r.toLinearMap)
    (hp' : ep'.toLinearMap = p'.toLinearMap)
    (hq' : eq'.toLinearMap = q'.toLinearMap)
    (hr' : er'.toLinearMap = r'.toLinearMap)
    (I : IntertwiningOperator X Y Z) :
    mapLinearEquiv p' q' r' ep' eq' er' hp' hq' hr'
        (mapLinearEquiv p q r ep eq er hp hq hr I) =
      mapLinearEquiv (p'.comp p) (q'.comp q) (r'.comp r)
        (ep.trans ep') (eq.trans eq') (er.trans er')
        (by
          change ep'.toLinearMap.comp ep.toLinearMap = _
          rw [hp, hp', Hom.toLinearMap_comp])
        (by
          change eq'.toLinearMap.comp eq.toLinearMap = _
          rw [hq, hq', Hom.toLinearMap_comp])
        (by
          change er'.toLinearMap.comp er.toLinearMap = _
          rw [hr, hr', Hom.toLinearMap_comp]) I := by
  apply mode_injective
  exact funext fun n ↦ LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by
    rw [mode_mapLinearEquiv, mode_mapLinearEquiv, mode_mapLinearEquiv]
    rfl

variable {M₀ N₀ P₀ M₀' N₀' P₀' : Type*}
  [AddCommGroup M₀] [Module K M₀] [AddCommGroup N₀] [Module K N₀]
  [AddCommGroup P₀] [Module K P₀] [AddCommGroup M₀'] [Module K M₀']
  [AddCommGroup N₀'] [Module K N₀'] [AddCommGroup P₀'] [Module K P₀']
  {X₀ : A₀.WeakModule M₀} {Y₀ : A₀.WeakModule N₀} {Z₀ : A₀.WeakModule P₀}
  {X₀' : A₀.WeakModule M₀'} {Y₀' : A₀.WeakModule N₀'} {Z₀' : A₀.WeakModule P₀'}

/-- Carrier transport commutes with arbitrary module maps in the three commuting squares. -/
theorem mapLinearEquiv_map
    (p : Hom X X') (q : Hom Y Y') (r : Hom Z Z')
    (p₀ : Hom X₀ X₀') (q₀ : Hom Y₀ Y₀') (r₀ : Hom Z₀ Z₀')
    (e : M ≃ₗ[K] M') (d : N ≃ₗ[K] N') (c : P ≃ₗ[K] P')
    (e₀ : M₀ ≃ₗ[K] M₀') (d₀ : N₀ ≃ₗ[K] N₀') (c₀ : P₀ ≃ₗ[K] P₀')
    (he : e.toLinearMap = p.toLinearMap) (hd : d.toLinearMap = q.toLinearMap)
    (hc : c.toLinearMap = r.toLinearMap) (he₀ : e₀.toLinearMap = p₀.toLinearMap)
    (hd₀ : d₀.toLinearMap = q₀.toLinearMap) (hc₀ : c₀.toLinearMap = r₀.toLinearMap)
    (u : Hom X₀ X) (v : Hom Y₀ Y) (w : Hom Z Z₀)
    (u' : Hom X₀' X') (v' : Hom Y₀' Y') (w' : Hom Z' Z₀')
    (hu : p.comp u = u'.comp p₀) (hv : q.comp v = v'.comp q₀)
    (hw : r₀.comp w = w'.comp r) (I : IntertwiningOperator X Y Z) :
    mapLinearEquiv p₀ q₀ r₀ e₀ d₀ c₀ he₀ hd₀ hc₀ (I.map u v w) =
      (mapLinearEquiv p q r e d c he hd hc I).map u' v' w' := by
  have h₁ (x : M₀) : e (u x) = u' (e₀ x) := by
    change e.toLinearMap (u x) = u' (e₀.toLinearMap x)
    rw [he, he₀, Hom.coe_toLinearMap, Hom.coe_toLinearMap]
    simpa only [Hom.comp_apply] using congrArg (fun g : Hom X₀ X' ↦ g x) hu
  have h₂ (y : N₀) : d (v y) = v' (d₀ y) := by
    change d.toLinearMap (v y) = v' (d₀.toLinearMap y)
    rw [hd, hd₀, Hom.coe_toLinearMap, Hom.coe_toLinearMap]
    simpa only [Hom.comp_apply] using congrArg (fun g : Hom Y₀ Y' ↦ g y) hv
  have h₃ (z : P) : c₀ (w z) = w' (c z) := by
    change c₀.toLinearMap (w z) = w' (c.toLinearMap z)
    rw [hc₀, hc, Hom.coe_toLinearMap, Hom.coe_toLinearMap]
    simpa only [Hom.comp_apply] using congrArg (fun g : Hom Z Z₀' ↦ g z) hw
  have h₁' (a : M₀') : e.symm (u' a) = u (e₀.symm a) :=
    e.injective (by rw [e.apply_symm_apply, h₁, e₀.apply_symm_apply])
  have h₂' (b : N₀') : d.symm (v' b) = v (d₀.symm b) :=
    d.injective (by rw [d.apply_symm_apply, h₂, d₀.apply_symm_apply])
  apply mode_injective
  exact funext fun n ↦ LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by
    simp only [mode_mapLinearEquiv, mode_map_apply, h₁', h₂', h₃]

variable {B' : A.WeakModule M'} {C' : A.WeakModule N'} {D' : A.WeakModule P'}

/-- Change the conformal state algebra and transport all three module carriers. -/
noncomputable def conformalTransport
    (hf : f A.conformalVector = A'.conformalVector) (hsurj : Function.Surjective f)
    (p : Hom (B.pullback f) B') (q : Hom (C.pullback f) C') (r : Hom (D.pullback f) D')
    (ep : M ≃ₗ[K] M') (eq : N ≃ₗ[K] N') (er : P ≃ₗ[K] P')
    (hp : ep.toLinearMap = p.toLinearMap)
    (hq : eq.toLinearMap = q.toLinearMap)
    (hr : er.toLinearMap = r.toLinearMap) :
    IntertwiningOperator B C D ≃ₗ[K] IntertwiningOperator B' C' D' :=
  (conformalPullbackLinearEquiv hf hsurj).trans (mapLinearEquiv p q r ep eq er hp hq hr)

/-- Changing the state algebra introduces no coefficient change beyond the three carrier maps. -/
theorem mode_conformalTransport
    (hf : f A.conformalVector = A'.conformalVector) (hsurj : Function.Surjective f)
    (p : Hom (B.pullback f) B') (q : Hom (C.pullback f) C') (r : Hom (D.pullback f) D')
    (ep : M ≃ₗ[K] M') (eq : N ≃ₗ[K] N') (er : P ≃ₗ[K] P')
    (hp : ep.toLinearMap = p.toLinearMap)
    (hq : eq.toLinearMap = q.toLinearMap)
    (hr : er.toLinearMap = r.toLinearMap)
    (I : IntertwiningOperator B C D) (n : K) (a : M') (b : N') :
    (conformalTransport hf hsurj p q r ep eq er hp hq hr I).mode n a b =
      er (I.mode n (ep.symm a) (eq.symm b)) := by
  rw [conformalTransport, LinearEquiv.trans_apply, mode_mapLinearEquiv]
  change er ((I.conformalPullback hf).mode n (ep.symm a) (eq.symm b)) = _
  rw [mode_conformalPullback]

/-- Inverse transport uses the forward input maps and the inverse output map at every mode. -/
theorem mode_conformalTransport_symm
    (hf : f A.conformalVector = A'.conformalVector) (hsurj : Function.Surjective f)
    (p : Hom (B.pullback f) B') (q : Hom (C.pullback f) C') (r : Hom (D.pullback f) D')
    (ep : M ≃ₗ[K] M') (eq : N ≃ₗ[K] N') (er : P ≃ₗ[K] P')
    (hp : ep.toLinearMap = p.toLinearMap)
    (hq : eq.toLinearMap = q.toLinearMap)
    (hr : er.toLinearMap = r.toLinearMap)
    (I : IntertwiningOperator B' C' D') (n : K) (a : M) (b : N) :
    ((conformalTransport hf hsurj p q r ep eq er hp hq hr).symm I).mode n a b =
      er.symm (I.mode n (ep a) (eq b)) := by
  change ((I.map p q (r.symmOfLinearEquiv er hr)).ofConformalPullback hf hsurj).mode n a b = _
  rw [mode_ofConformalPullback, mode_map_apply, Hom.symmOfLinearEquiv_apply]
  change er.symm (I.mode n (p.toLinearMap a) (q.toLinearMap b)) = _
  simp only [← hp, ← hq, LinearEquiv.coe_toLinearMap]

end Equivalence

end TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator
