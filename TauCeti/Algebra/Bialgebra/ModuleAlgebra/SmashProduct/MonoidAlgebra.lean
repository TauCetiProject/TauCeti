/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.SmashProduct
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Smash products with monoid algebras

An action `φ : M →* (A →ₐ[R] A)` of a monoid by algebra endomorphisms makes `A` a module algebra
over the monoid algebra `R[M]`, with `single m r` acting as `r • φ m`; the smash product
`A # R[M]` has the product `(a # m)(b # x) = a φ_m(b) # m x`.

When `A = H` is a bialgebra and `M` acts by bialgebra endomorphisms, `H # R[M]` is a bialgebra,
with `Δ(h # m) = Σ (h₁ # m) ⊗ (h₂ # m)` and `ε(h # m) = ε(h)`, and the inclusions `h ↦ h # 1`
and `x ↦ 1 # x` are bialgebra maps. When moreover `H` is a Hopf algebra and `M = G` is a group,
`H # R[G]` is a Hopf algebra with antipode `S(h # g) = φ_{g⁻¹}(S h) # g⁻¹`, and the two
inclusions commute with the antipodes. No finiteness of `G` or `H` is assumed, and nothing is
divided by the order of `G`.

The comultiplication and the counit are built as algebra maps by the universal property of the
smash product (`SmashProduct.lift`), so that their multiplicativity is automatic; the coalgebra
axioms are checked on the two inclusions. The antipode is the linear map
`h # g ↦ φ_{g⁻¹}(S h) # g⁻¹`, and the antipode identities are checked on the elements `h # g`.

## Main definitions

* `TauCeti.LeftModuleAlgebra.ofMonoidHom φ`: the `R[M]`-module algebra structure of an action by
  algebra endomorphisms.
* `TauCeti.LeftModuleAlgebra.ofBialgMonoidHom φ`: the same for an action by bialgebra
  endomorphisms.
* `TauCeti.LeftModuleAlgebra.SmashProduct.comulAlgHom φ`,
  `TauCeti.LeftModuleAlgebra.SmashProduct.counitAlgHom φ`: the comultiplication and the counit of
  `H # R[M]`.
* `TauCeti.LeftModuleAlgebra.SmashProduct.instBialgebra`: the bialgebra `H # R[M]`.
* `TauCeti.LeftModuleAlgebra.SmashProduct.antipode φ` and
  `TauCeti.LeftModuleAlgebra.SmashProduct.instHopfAlgebra`: the Hopf algebra `H # R[G]`.
* `TauCeti.LeftModuleAlgebra.SmashProduct.includeABialgHom φ`,
  `TauCeti.LeftModuleAlgebra.SmashProduct.includeHBialgHom φ`: the inclusions as bialgebra maps.

## Main results

* `TauCeti.LeftModuleAlgebra.SmashProduct.pure_single_mul_pure`: the product formula.
* `TauCeti.LeftModuleAlgebra.SmashProduct.comul_pure_single`: the comultiplication formula.
* `TauCeti.LeftModuleAlgebra.SmashProduct.mul_antipode_rTensor_comul` and
  `TauCeti.LeftModuleAlgebra.SmashProduct.mul_antipode_lTensor_comul`: the two antipode identities.
* `TauCeti.LeftModuleAlgebra.SmashProduct.antipode_includeA` and
  `TauCeti.LeftModuleAlgebra.SmashProduct.antipode_includeH`: the inclusions are Hopf maps.

## References

* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS 82, AMS, 1993, §4.1.
* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, AMS, 2015, §4.15.
-/

public section

open scoped TensorProduct Coalgebra
open Coalgebra TensorProduct MonoidAlgebra

namespace TauCeti

namespace LeftModuleAlgebra

variable {R M A : Type*} [CommSemiring R] [Monoid M] [Semiring A] [Algebra R A]

/-- The monoid of algebra endomorphisms acting on `A` by `R`-linear maps. -/
private def toEnd (φ : M →* (A →ₐ[R] A)) : M →* Module.End R A where
  toFun m := (φ m).toLinearMap
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

/-- The module algebra structure of `A` over the monoid algebra `R[M]` defined by an action of
`M` on `A` by algebra endomorphisms: `single m r` acts as `r • φ m`. -/
noncomputable def ofMonoidHom (φ : M →* (A →ₐ[R] A)) : LeftModuleAlgebra R R[M] A where
  action := MonoidAlgebra.lift R (Module.End R A) M (toEnd φ)
  action_one x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy, add_smul]
    | single m r => simp [toEnd]
  action_mul x a b := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy, map_add]
    | single m r => simp [toEnd, Module.endTensorEndAlgHom_apply]

/-- The element `single m r` of `R[M]` acts as `r • φ m`. -/
@[simp]
theorem ofMonoidHom_action_single (φ : M →* (A →ₐ[R] A)) (m : M) (r : R) (a : A) :
    (ofMonoidHom φ).action (single m r) a = r • φ m a := by
  simp [ofMonoidHom, toEnd]

/-- The comultiplication of `single m 1` in `R[M]`, as a representation `single m 1 ⊗ single m 1`
indexed by `Unit`. -/
noncomputable def reprSingle (m : M) : Repr R (single m (1 : R)) Unit where
  index := {()}
  left _ := single m 1
  right _ := single m 1
  eq := by simp

/-- For the action of a monoid by algebra endomorphisms, smash compatibility of a pair of algebra
maps is the relation `fH(m) fA(a) = fA(φ m a) fH(m)` on the elements of `M`. -/
theorem smashCompatible_ofMonoidHom_iff {C : Type*} [Semiring C] [Algebra R C]
    {φ : M →* (A →ₐ[R] A)} {fA : A →ₐ[R] C} {fH : R[M] →ₐ[R] C} :
    (ofMonoidHom φ).SmashCompatible fA fH ↔
      ∀ m a, fH (single m 1) * fA a = fA (φ m a) * fH (single m 1) := by
  refine ⟨fun hc m a => by simpa [reprSingle] using hc.mul_eq_sum (reprSingle m) a,
    fun h => (smashCompatible_iff (ℛ R)).mpr fun x a => ?_⟩
  suffices key : fH x * fA a = LinearMap.mul' R C (TensorProduct.map
      (fA.toLinearMap ∘ₗ LinearMap.applyₗ a ∘ₗ (ofMonoidHom φ).action.toLinearMap)
      fH.toLinearMap (comul x)) by
    simpa [← (ℛ R x).eq, map_sum] using key
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, add_mul, map_add]
  | single m r =>
    have e : single m r = r • single m (1 : R) := by simp
    simp only [e, map_smul]
    simp [h m a]

namespace SmashProduct

variable {φ : M →* (A →ₐ[R] A)}

/-- The covariance relation `(1 # m)(a # 1) = (φ m a # 1)(1 # m)` for a monoid acting by algebra
endomorphisms. -/
theorem includeH_single_mul_includeA (m : M) (a : A) :
    includeH (μ := ofMonoidHom φ) (single m 1) * includeA a =
      includeA (φ m a) * includeH (single m 1) := by
  simp [includeH_mul_includeA (reprSingle (R := R) m), reprSingle]

/-- The product formula `(a # m)(b # x) = a φ_m(b) # m x` for a monoid acting by algebra
endomorphisms. -/
theorem pure_single_mul_pure (a b : A) (m : M) (x : R[M]) :
    pure (μ := ofMonoidHom φ) a (single m 1) * pure b x = pure (a * φ m b) (single m 1 * x) := by
  simp [pure_mul_pure (reprSingle (R := R) m), reprSingle]

end SmashProduct

section Bialgebra

variable {H : Type*} [Semiring H] [Bialgebra R H]

/-- The module algebra structure of a bialgebra `H` over `R[M]` defined by an action of `M` on `H`
by bialgebra endomorphisms. -/
noncomputable def ofBialgMonoidHom (φ : M →* (H →ₐc[R] H)) : LeftModuleAlgebra R R[M] H :=
  ofMonoidHom
    { toFun m := (φ m : H →ₐ[R] H)
      map_one' := by ext; simp
      map_mul' _ _ := by ext; simp }

/-- The element `single m r` of `R[M]` acts as `r • φ m`. -/
@[simp]
theorem ofBialgMonoidHom_action_single (φ : M →* (H →ₐc[R] H)) (m : M) (r : R) (h : H) :
    (ofBialgMonoidHom φ).action (single m r) h = r • φ m h := by
  simp [ofBialgMonoidHom]

/-- For the action of a monoid by bialgebra endomorphisms, smash compatibility of a pair of
algebra maps is the relation `fH(m) fA(a) = fA(φ m a) fH(m)` on the elements of `M`. -/
theorem smashCompatible_ofBialgMonoidHom_iff {C : Type*} [Semiring C] [Algebra R C]
    {φ : M →* (H →ₐc[R] H)} {fA : H →ₐ[R] C} {fH : R[M] →ₐ[R] C} :
    (ofBialgMonoidHom φ).SmashCompatible fA fH ↔
      ∀ m a, fH (single m 1) * fA a = fA (φ m a) * fH (single m 1) :=
  smashCompatible_ofMonoidHom_iff

namespace SmashProduct

variable (φ : M →* (H →ₐc[R] H))

/-- The product formula `(a # m)(b # x) = a φ_m(b) # m x` for a monoid acting by bialgebra
endomorphisms. -/
theorem pure_single_mul_pure_ofBialgMonoidHom (a b : H) (m : M) (x : R[M]) :
    pure (μ := ofBialgMonoidHom φ) a (single m 1) * pure b x =
      pure (a * φ m b) (single m 1 * x) :=
  pure_single_mul_pure a b m x

/-- The comultiplication of `H # R[M]` as an algebra map: `Δ(h # m) = Σ (h₁ # m) ⊗ (h₂ # m)`. -/
noncomputable def comulAlgHom : SmashProduct (ofBialgMonoidHom φ) →ₐ[R]
    SmashProduct (ofBialgMonoidHom φ) ⊗[R] SmashProduct (ofBialgMonoidHom φ) :=
  lift ((Algebra.TensorProduct.map includeA includeA).comp (Bialgebra.comulAlgHom R H))
    ((Algebra.TensorProduct.map includeH includeH).comp (Bialgebra.comulAlgHom R R[M])) <|
    smashCompatible_ofBialgMonoidHom_iff.mpr fun m a => by
      have hc (c : H) : includeH (μ := ofBialgMonoidHom φ) (single m (1 : R)) * includeA c =
          includeA (φ m c) * includeH (single m 1) :=
        includeH_single_mul_includeA m c
      have key (t : H ⊗[R] H) :
          (includeH (μ := ofBialgMonoidHom φ) (single m (1 : R)) ⊗ₜ[R]
            includeH (μ := ofBialgMonoidHom φ) (single m (1 : R))) *
            Algebra.TensorProduct.map includeA includeA t =
          Algebra.TensorProduct.map includeA includeA
            (TensorProduct.map (φ m).toLinearMap (φ m).toLinearMap t) *
          (includeH (μ := ofBialgMonoidHom φ) (single m (1 : R)) ⊗ₜ[R]
            includeH (μ := ofBialgMonoidHom φ) (single m (1 : R))) := by
        induction t using TensorProduct.inductionOn with
        | tmul a b =>
          rw [Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul,
            Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, hc, hc]
          rfl
        | add s t hs ht => rw [map_add, map_add, map_add, mul_add, add_mul, hs, ht]
      have e : comul (R := R) (φ m a) = TensorProduct.map (φ m).toLinearMap (φ m).toLinearMap
          (comul a) := by simp
      change _ * _ = Algebra.TensorProduct.map includeA includeA (comul (φ m a)) * _
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
        Bialgebra.comulAlgHom_apply, MonoidAlgebra.comul_single, CommSemiring.comul_apply,
        TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, e]
      exact key _

/-- The comultiplication of `h # 1` is `Σ (h₁ # 1) ⊗ (h₂ # 1)`. -/
@[simp]
theorem comulAlgHom_includeA (a : H) :
    comulAlgHom φ (includeA a) = Algebra.TensorProduct.map includeA includeA (comul a) := by
  rw [comulAlgHom, lift_includeA]
  rfl

/-- The comultiplication of `1 # x` is `Σ (1 # x₁) ⊗ (1 # x₂)`. -/
@[simp]
theorem comulAlgHom_includeH (x : R[M]) :
    comulAlgHom φ (includeH x) = Algebra.TensorProduct.map includeH includeH (comul x) := by
  rw [comulAlgHom, lift_includeH]
  rfl

/-- The counit of `H # R[M]` as an algebra map: `ε(h # m) = ε(h)`. -/
noncomputable def counitAlgHom : SmashProduct (ofBialgMonoidHom φ) →ₐ[R] R :=
  lift (Bialgebra.counitAlgHom R H) (Bialgebra.counitAlgHom R R[M]) <|
    smashCompatible_ofBialgMonoidHom_iff.mpr fun m a => by simp [mul_comm]

/-- The counit of `h # x` is `ε(h) ε(x)`. -/
@[simp]
theorem counitAlgHom_pure (a : H) (x : R[M]) :
    counitAlgHom φ (pure a x) = counit a * counit x := by
  rw [counitAlgHom, lift_pure]
  rfl

/-- The counit of `h # 1` is `ε(h)`. -/
@[simp]
theorem counitAlgHom_includeA (a : H) : counitAlgHom φ (includeA a) = counit a := by
  rw [counitAlgHom, lift_includeA]
  rfl

/-- The counit of `1 # x` is `ε(x)`. -/
@[simp]
theorem counitAlgHom_includeH (x : R[M]) : counitAlgHom φ (includeH x) = counit x := by
  rw [counitAlgHom, lift_includeH]
  rfl

variable {φ}

/-- Coassociativity of `comulAlgHom φ` along an algebra map out of a bialgebra that intertwines
the comultiplications. -/
private theorem coassoc_comp {C : Type*} [Semiring C] [Bialgebra R C]
    (f : C →ₐ[R] SmashProduct (ofBialgMonoidHom φ))
    (hf : ∀ c, comulAlgHom φ (f c) = Algebra.TensorProduct.map f f (comul c)) :
    ((Algebra.TensorProduct.assoc R R R _ _ _).toAlgHom.comp
      ((Algebra.TensorProduct.map (comulAlgHom φ) (.id R _)).comp (comulAlgHom φ))).comp f =
      ((Algebra.TensorProduct.map (.id R _) (comulAlgHom φ)).comp (comulAlgHom φ)).comp f := by
  have hm (t : C ⊗[R] C) : Algebra.TensorProduct.map f f t =
      TensorProduct.map f.toLinearMap f.toLinearMap t := rfl
  have h₁ (t : C ⊗[R] C) : Algebra.TensorProduct.map (comulAlgHom φ) (.id R _)
      (Algebra.TensorProduct.map f f t) = TensorProduct.map
        (TensorProduct.map f.toLinearMap f.toLinearMap) f.toLinearMap (comul.rTensor C t) := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [hf, hm]
    | add s t hs ht => simp only [map_add, hs, ht]
  have h₂ (t : C ⊗[R] C) : Algebra.TensorProduct.map (.id R _) (comulAlgHom φ)
      (Algebra.TensorProduct.map f f t) = TensorProduct.map f.toLinearMap
        (TensorProduct.map f.toLinearMap f.toLinearMap) (comul.lTensor C t) := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [hf, hm]
    | add s t hs ht => simp only [map_add, hs, ht]
  refine AlgHom.ext fun c => ?_
  change Algebra.TensorProduct.assoc R R R _ _ _ (Algebra.TensorProduct.map (comulAlgHom φ)
    (.id R _) (comulAlgHom φ (f c))) = Algebra.TensorProduct.map (.id R _) (comulAlgHom φ)
    (comulAlgHom φ (f c))
  rw [hf, h₁, h₂, ← coassoc_apply]
  exact congr($(TensorProduct.map_map_comp_assoc_eq f.toLinearMap f.toLinearMap f.toLinearMap)
    (comul.rTensor C (comul c))).symm

/-- The left counit law of `comulAlgHom φ` along an algebra map out of a bialgebra that
intertwines the comultiplications and the counits. -/
private theorem rTensor_counit_comp {C : Type*} [Semiring C] [Bialgebra R C]
    (f : C →ₐ[R] SmashProduct (ofBialgMonoidHom φ))
    (hf : ∀ c, comulAlgHom φ (f c) = Algebra.TensorProduct.map f f (comul c))
    (hε : ∀ c, counitAlgHom φ (f c) = counit c) :
    ((Algebra.TensorProduct.map (counitAlgHom φ) (.id R _)).comp (comulAlgHom φ)).comp f =
      (Algebra.TensorProduct.lid R _).symm.toAlgHom.comp f := by
  have h (t : C ⊗[R] C) : Algebra.TensorProduct.map (counitAlgHom φ) (.id R _)
      (Algebra.TensorProduct.map f f t) = f.toLinearMap.lTensor R (counit.rTensor C t) := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [hε]
    | add s t hs ht => simp only [map_add, hs, ht]
  refine AlgHom.ext fun c => ?_
  change Algebra.TensorProduct.map (counitAlgHom φ) (.id R _) (comulAlgHom φ (f c)) = 1 ⊗ₜ f c
  rw [hf, h, rTensor_counit_comul, LinearMap.lTensor_tmul]
  rfl

/-- The right counit law of `comulAlgHom φ` along an algebra map out of a bialgebra that
intertwines the comultiplications and the counits. -/
private theorem lTensor_counit_comp {C : Type*} [Semiring C] [Bialgebra R C]
    (f : C →ₐ[R] SmashProduct (ofBialgMonoidHom φ))
    (hf : ∀ c, comulAlgHom φ (f c) = Algebra.TensorProduct.map f f (comul c))
    (hε : ∀ c, counitAlgHom φ (f c) = counit c) :
    ((Algebra.TensorProduct.map (.id R _) (counitAlgHom φ)).comp (comulAlgHom φ)).comp f =
      (Algebra.TensorProduct.rid R R _).symm.toAlgHom.comp f := by
  have h (t : C ⊗[R] C) : Algebra.TensorProduct.map (.id R _) (counitAlgHom φ)
      (Algebra.TensorProduct.map f f t) = f.toLinearMap.rTensor R (counit.lTensor C t) := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [hε]
    | add s t hs ht => simp only [map_add, hs, ht]
  refine AlgHom.ext fun c => ?_
  change Algebra.TensorProduct.map (.id R _) (counitAlgHom φ) (comulAlgHom φ (f c)) = f c ⊗ₜ 1
  rw [hf, h, lTensor_counit_comul, LinearMap.rTensor_tmul]
  rfl

variable (φ) in
/-- Coassociativity of the comultiplication of `H # R[M]`. -/
theorem coassoc_comulAlgHom :
    (Algebra.TensorProduct.assoc R R R _ _ _).toAlgHom.comp
      ((Algebra.TensorProduct.map (comulAlgHom φ) (.id R _)).comp (comulAlgHom φ)) =
      (Algebra.TensorProduct.map (.id R _) (comulAlgHom φ)).comp (comulAlgHom φ) :=
  algHom_ext (coassoc_comp _ (comulAlgHom_includeA φ)) (coassoc_comp _ (comulAlgHom_includeH φ))

variable (φ) in
/-- The left counit law of `H # R[M]`. -/
theorem map_counitAlgHom_comp_comulAlgHom :
    (Algebra.TensorProduct.map (counitAlgHom φ) (.id R _)).comp (comulAlgHom φ) =
      (Algebra.TensorProduct.lid R (SmashProduct (ofBialgMonoidHom φ))).symm.toAlgHom :=
  algHom_ext (rTensor_counit_comp _ (comulAlgHom_includeA φ) (counitAlgHom_includeA φ))
    (rTensor_counit_comp _ (comulAlgHom_includeH φ) (counitAlgHom_includeH φ))

variable (φ) in
/-- The right counit law of `H # R[M]`. -/
theorem map_id_counitAlgHom_comp_comulAlgHom :
    (Algebra.TensorProduct.map (.id R _) (counitAlgHom φ)).comp (comulAlgHom φ) =
      (Algebra.TensorProduct.rid R R (SmashProduct (ofBialgMonoidHom φ))).symm.toAlgHom :=
  algHom_ext (lTensor_counit_comp _ (comulAlgHom_includeA φ) (counitAlgHom_includeA φ))
    (lTensor_counit_comp _ (comulAlgHom_includeH φ) (counitAlgHom_includeH φ))

variable (φ) in
/-- The bialgebra structure of the smash product `H # R[M]` for an action of `M` on `H` by
bialgebra endomorphisms: `Δ(h # m) = Σ (h₁ # m) ⊗ (h₂ # m)` and `ε(h # m) = ε(h)`. -/
noncomputable instance instBialgebra : Bialgebra R (SmashProduct (ofBialgMonoidHom φ)) :=
  Bialgebra.ofAlgHom (comulAlgHom φ) (counitAlgHom φ) (coassoc_comulAlgHom φ)
    (map_counitAlgHom_comp_comulAlgHom φ) (map_id_counitAlgHom_comp_comulAlgHom φ)

/-- The comultiplication of `H # R[M]` is `comulAlgHom φ`. -/
@[simp]
theorem comul_eq_comulAlgHom (x : SmashProduct (ofBialgMonoidHom φ)) :
    comul (R := R) x = comulAlgHom φ x :=
  rfl

/-- The counit of `H # R[M]` is `counitAlgHom φ`. -/
@[simp]
theorem counit_eq_counitAlgHom (x : SmashProduct (ofBialgMonoidHom φ)) :
    counit (R := R) x = counitAlgHom φ x :=
  rfl

/-- The comultiplication `Δ(h # m) = Σ (h₁ # m) ⊗ (h₂ # m)` of `H # R[M]`, in any representation
of `Δ h`. -/
theorem comul_pure_single {a : H} {ι : Type*} (r : Repr R a ι) (m : M) :
    comul (R := R) (pure (μ := ofBialgMonoidHom φ) a (single m 1)) =
      ∑ i ∈ r.index, pure (r.left i) (single m 1) ⊗ₜ[R] pure (r.right i) (single m 1) := by
  rw [comul_eq_comulAlgHom, ← includeA_mul_includeH, map_mul, comulAlgHom_includeA,
    comulAlgHom_includeH, ← r.eq, MonoidAlgebra.comul_single, CommSemiring.comul_apply,
    TensorProduct.map_tmul, map_sum, Finset.sum_mul]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- The counit `ε(h # x) = ε(h) ε(x)` of `H # R[M]`. -/
theorem counit_pure (a : H) (x : R[M]) :
    counit (R := R) (pure (μ := ofBialgMonoidHom φ) a x) = counit a * counit x :=
  counitAlgHom_pure φ a x

/-- Two linear maps out of `H # R[M]` agree when they agree on the elements `h # g`. -/
theorem lhom_ext_single {N : Type*} [AddCommMonoid N] [Module R N]
    {f f' : SmashProduct (ofBialgMonoidHom φ) →ₗ[R] N}
    (h : ∀ a g, f (pure a (single g 1)) = f' (pure a (single g 1))) : f = f' := by
  refine lhom_ext fun a x => ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [pure_add_right, map_add, hx, hy]
  | single g r =>
    rw [show single g r = r • single g (1 : R) by simp, pure_smul_right, map_smul, map_smul, h]

variable (φ) in
/-- The inclusion `h ↦ h # 1` as a bialgebra map. -/
noncomputable def includeABialgHom : H →ₐc[R] SmashProduct (ofBialgMonoidHom φ) :=
  BialgHom.ofAlgHom includeA (AlgHom.ext fun a => by simp)
    (AlgHom.ext fun a => by simp)

variable (φ) in
/-- The inclusion `x ↦ 1 # x` as a bialgebra map. -/
noncomputable def includeHBialgHom : R[M] →ₐc[R] SmashProduct (ofBialgMonoidHom φ) :=
  BialgHom.ofAlgHom includeH (AlgHom.ext fun a => by simp)
    (AlgHom.ext fun a => by simp)

/-- The bialgebra map `includeABialgHom φ` is `includeA`. -/
@[simp]
theorem includeABialgHom_apply (a : H) : includeABialgHom φ a = includeA a :=
  (rfl)

/-- The bialgebra map `includeHBialgHom φ` is `includeH`. -/
@[simp]
theorem includeHBialgHom_apply (x : R[M]) : includeHBialgHom φ x = includeH x :=
  (rfl)

end SmashProduct

end Bialgebra

section HopfAlgebra

variable {G H : Type*} [Group G] [Semiring H] [HopfAlgebra R H]

namespace SmashProduct

variable (φ : G →* (H →ₐc[R] H))

/-- The identification of the underlying module of `H # R[G]` with `G →₀ H`, `h # g ↦ single g h`.
-/
private noncomputable def finsuppEquiv : SmashProduct (ofBialgMonoidHom φ) ≃ₗ[R] G →₀ H :=
  open scoped Classical in
  linearEquivTensor _ ≪≫ₗ LinearEquiv.lTensor H (MonoidAlgebra.coeffLinearEquiv R) ≪≫ₗ
    TensorProduct.finsuppScalarRight R R H G

/-- The element `h # single g r` corresponds to `single g (r • h)`. -/
private theorem finsuppEquiv_pure (a : H) (g : G) (r : R) :
    finsuppEquiv φ (pure a (single g r)) = Finsupp.single g (r • a) := by
  ext k
  classical
  simp [finsuppEquiv, Finsupp.single_apply, apply_ite (· • a)]

/-- The element `single g h` corresponds to `h # g`. -/
private theorem finsuppEquiv_symm_single (a : H) (g : G) :
    (finsuppEquiv φ).symm (Finsupp.single g a) = pure a (single g 1) := by
  rw [LinearEquiv.symm_apply_eq, finsuppEquiv_pure, one_smul]

/-- The antipode of `H # R[G]`, `S(h # g) = φ_{g⁻¹}(S h) # g⁻¹`. -/
noncomputable def antipode : SmashProduct (ofBialgMonoidHom φ) →ₗ[R]
    SmashProduct (ofBialgMonoidHom φ) :=
  (finsuppEquiv φ).symm.toLinearMap ∘ₗ
    Finsupp.lsum R (fun g => Finsupp.lsingle g⁻¹ ∘ₗ (φ g⁻¹).toLinearMap ∘ₗ
      HopfAlgebra.antipode R) ∘ₗ (finsuppEquiv φ).toLinearMap

/-- The antipode `S(h # g) = φ_{g⁻¹}(S h) # g⁻¹`. -/
@[simp]
theorem antipode_pure_single (a : H) (g : G) :
    antipode φ (pure a (single g 1)) = pure (φ g⁻¹ (HopfAlgebra.antipode R a)) (single g⁻¹ 1) := by
  simp [antipode, finsuppEquiv_pure, finsuppEquiv_symm_single]

/-- The antipode identity `Σ S(x₁) x₂ = ε(x) 1` of `H # R[G]`. -/
theorem mul_antipode_rTensor_comul :
    LinearMap.mul' R _ ∘ₗ (antipode φ).rTensor _ ∘ₗ comul =
      Algebra.linearMap R (SmashProduct (ofBialgMonoidHom φ)) ∘ₗ counit := by
  refine lhom_ext_single fun a g => ?_
  simp only [LinearMap.comp_apply, comul_pure_single (ℛ R a), map_sum, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply, antipode_pure_single]
  rw [Finset.sum_congr rfl fun i _ => pure_single_mul_pure_ofBialgMonoidHom φ _ _ _ _]
  have hs (f : H × H → H) (x : R[G]) : ∑ i ∈ (ℛ R a).index, pure (μ := ofBialgMonoidHom φ) (f i) x =
      pure (∑ i ∈ (ℛ R a).index, f i) x := by
    simp only [← linearEquivTensor_symm_tmul, ← map_sum, ← TensorProduct.sum_tmul]
  simp only [← map_mul, hs, ← map_sum, HopfAlgebra.sum_antipode_mul_eq_smul, map_smul,
    map_one, single_mul_single, inv_mul_cancel, mul_one, pure_smul_left, ← MonoidAlgebra.one_def,
    pure_one_one]
  simp [Algebra.algebraMap_eq_smul_one]

/-- The antipode identity `Σ x₁ S(x₂) = ε(x) 1` of `H # R[G]`. -/
theorem mul_antipode_lTensor_comul :
    LinearMap.mul' R _ ∘ₗ (antipode φ).lTensor _ ∘ₗ comul =
      Algebra.linearMap R (SmashProduct (ofBialgMonoidHom φ)) ∘ₗ counit := by
  refine lhom_ext_single fun a g => ?_
  have hg (c : H) : φ g (φ g⁻¹ c) = c := by
    rw [← BialgHom.mul_apply, ← map_mul, mul_inv_cancel, map_one, BialgHom.one_apply]
  have hs (f : H × H → H) (x : R[G]) : ∑ i ∈ (ℛ R a).index, pure (μ := ofBialgMonoidHom φ) (f i) x =
      pure (∑ i ∈ (ℛ R a).index, f i) x := by
    simp only [← linearEquivTensor_symm_tmul, ← map_sum, ← TensorProduct.sum_tmul]
  simp only [LinearMap.comp_apply, comul_pure_single (ℛ R a), map_sum, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply, antipode_pure_single, pure_single_mul_pure_ofBialgMonoidHom, hg,
    hs, HopfAlgebra.sum_mul_antipode_eq_smul]
  simp [Algebra.algebraMap_eq_smul_one, ← MonoidAlgebra.one_def]

/-- The Hopf algebra structure of the smash product `H # R[G]` for an action of a group `G` on a
Hopf algebra `H` by bialgebra automorphisms, with antipode `S(h # g) = φ_{g⁻¹}(S h) # g⁻¹`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (SmashProduct (ofBialgMonoidHom φ)) where
  toBialgebra := instBialgebra φ
  antipode := antipode φ
  mul_antipode_rTensor_comul := mul_antipode_rTensor_comul φ
  mul_antipode_lTensor_comul := mul_antipode_lTensor_comul φ

/-- The antipode of the Hopf algebra `H # R[G]` is `SmashProduct.antipode φ`. -/
@[simp]
theorem hopfAlgebra_antipode_eq (x : SmashProduct (ofBialgMonoidHom φ)) :
    HopfAlgebra.antipode R x = antipode φ x :=
  rfl

/-- The inclusion `h ↦ h # 1` commutes with the antipodes. -/
@[simp]
theorem antipode_includeA (a : H) :
    antipode φ (includeA a) = includeA (HopfAlgebra.antipode R a) := by
  rw [includeA_eq_pure, MonoidAlgebra.one_def, antipode_pure_single, inv_one, map_one,
    BialgHom.one_apply, includeA_eq_pure, MonoidAlgebra.one_def]

/-- The inclusion `x ↦ 1 # x` commutes with the antipodes. -/
@[simp]
theorem antipode_includeH (x : R[G]) :
    antipode φ (includeH x) = includeH (HopfAlgebra.antipode R x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g r =>
    rw [show single g r = r • single g (1 : R) by simp, map_smul, map_smul, map_smul, map_smul,
      includeH_eq_pure, antipode_pure_single, MonoidAlgebra.antipode_single, includeH_eq_pure]
    simp

end SmashProduct

end HopfAlgebra

end LeftModuleAlgebra

end TauCeti
