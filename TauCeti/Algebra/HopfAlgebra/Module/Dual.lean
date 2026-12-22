/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.Algebra.Bialgebra.Module.TensorProduct
public import TauCeti.LinearAlgebra.Coevaluation
public import TauCeti.LinearAlgebra.Dual.UnitEvaluation

/-!
# Contragredient Hopf algebra representations

For a representation `ρ : H →ₐ[R] Module.End R V`, its contragredient acts on the native
module dual by `(a φ)(v) = φ(ρ(S(a))v)`. Transposition reverses composition, so the antipode's
antimultiplicativity makes this an algebra representation. Transposing an intertwiner gives
an intertwiner in the reverse direction.

The ordinary evaluation map into the double dual intertwines the action twisted by `S²`.
For any `R`-algebra representation `ρ` on a reflexive module and any unit `g : Hˣ`,
`AlgHom.unitEvalEquiv` is evaluation after `ρ(g)`, as an `R`-linear equivalence with the double
dual. When `H` is a Hopf algebra and `S²(a) = g a g⁻¹`, this intertwines the original action with
the double contragredient. In particular it supplies the underlying maps of the pivotal comparison
for finite-dimensional Hopf modules; tensor compatibility requires additional group-like data.

For modules rather than representations, `TauCeti.BialgebraModule.Dual` is a type synonym of the
native dual carrying this contragredient action. Ordinary contraction `dualEval` and, for any
finite projective module over a commutative semiring, the coevaluation `dualCoeval` are `H`-linear
for the coproduct tensor product `BialgebraModule.Tensor` and the counit module
`BialgebraModule.Trivial`, by the two antipode identities. The bundled transpose `dualTranspose`
reverses composition, and `dualCongr` transports a module equivalence to contragredients.
Coevaluation is dinatural in `H`-linear maps (`tensorMap_left_comp_dualCoeval`), hence is
preserved by an equivalence on vectors and its inverse transpose on functionals
(`tensorMap_comp_dualCoeval`).
On a reflexive module, `TauCeti.BialgebraModule.unitEvalEquiv` is the comparison
`m ↦ (φ ↦ φ(g m))` with the double contragredient, as an `H`-linear equivalence, when the unit
`g` implements `S²`.

The construction uses Mathlib's `Module.Dual.transpose` and `dualTensorHomEquiv`, together with
the comparison from `TauCeti.LinearAlgebra.Dual.UnitEvaluation`. The dual and double-dual
conventions are those of Kassel, *Quantum Groups*, Chapter XIV.
-/

public noncomputable section

open Module HopfAlgebra

namespace AlgHom

section HopfDual

variable {R H V : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V]

/-- The contragredient representation, with action through the antipode on the argument
of a linear functional. -/
def hopfDual (ρ : H →ₐ[R] Module.End R V) : H →ₐ[R] Module.End R (Dual R V) :=
  .ofLinearMap (Dual.transpose.comp (ρ.toLinearMap.comp (antipode R)))
    (by ext φ v; simp [Dual.transpose_apply])
    (fun a b => by
      ext φ v
      simp [Dual.transpose_apply, antipode_mul_antidistrib, mul_apply_eq_comp])

/-- The contragredient action on a functional is precomposition with the antipode action. -/
@[simp]
theorem hopfDual_apply (ρ : H →ₐ[R] Module.End R V) (a : H) (φ : Dual R V) (v : V) :
    ρ.hopfDual a φ v = φ (ρ (antipode R a) v) := (rfl)

/-- Evaluation into the double contragredient intertwines the action twisted by `S²`. -/
@[simp]
theorem hopfDual_hopfDual_eval (ρ : H →ₐ[R] Module.End R V) (a : H) (v : V) :
    ρ.hopfDual.hopfDual a (Dual.eval R V v) =
      Dual.eval R V (ρ (antipode R (antipode R a)) v) := by
  ext φ
  simp

end HopfDual

/-- If `S²(a) = g a g⁻¹`, the double-dual comparison intertwines the action of `a` with its
double contragredient action. -/
theorem unitEvalEquiv_intertwines {R H V : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    [AddCommMonoid V] [Module R V] [Module.IsReflexive R V] (ρ : H →ₐ[R] Module.End R V)
    (g : Hˣ) {a : H} (hg : antipode R (antipode R a) = (g : H) * a * ↑g⁻¹) (v : V) :
    ρ.unitEvalEquiv g (ρ a v) = ρ.hopfDual.hopfDual a (ρ.unitEvalEquiv g v) := by
  have hcancel : ρ (↑g⁻¹ : H) (ρ (g : H) v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul]
    simp
  ext φ
  simp [hg, mul_apply_eq_comp, hcancel]

end AlgHom

namespace LinearMap

/-- The transpose of a map intertwining `S(a)` intertwines the contragredient actions of `a` in
the reverse direction. -/
theorem hopfDual_intertwines {R H V W : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    {ρ : H →ₐ[R] Module.End R V} {σ : H →ₐ[R] Module.End R W} (f : V →ₗ[R] W) (a : H)
    (hf : ∀ v : V, f (ρ (antipode R a) v) = σ (antipode R a) (f v)) (φ : Dual R W) :
    f.dualMap (σ.hopfDual a φ) = ρ.hopfDual a (f.dualMap φ) := by
  ext v
  simp [hf]

end LinearMap

namespace TauCeti.BialgebraModule

open scoped TensorProduct

/-- The linear dual over `R`, with a separate carrier for the contragredient action
`(a φ)(m) = φ(S(a) m)` of a Hopf algebra `H`.

As for `Tensor`, the synonym keeps the `H`-action apart from other actions on the native dual,
the base action is restriction of the `H`-action along the algebra map, and `dualEquiv`
identifies it with the native dual. -/
def Dual (R _H M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] := Module.Dual R M

variable (R H M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

instance : AddCommMonoid (Dual R H M) := inferInstanceAs (AddCommMonoid (Module.Dual R M))

instance (R H M : Type*) [CommRing R] [AddCommMonoid M] [Module R M] :
    AddCommGroup (Dual R H M) :=
  inferInstanceAs (AddCommGroup (Module.Dual R M))

section Action

variable [Semiring H] [HopfAlgebra R H] [Module H M] [IsScalarTower R H M]

/-- The contragredient module structure on the dual carrier. -/
@[no_expose] noncomputable instance : Module H (Dual R H M) :=
  Module.compHom (Module.Dual R M) (Algebra.lsmul R R M).hopfDual.toRingHom

/-- The base action is restriction of the contragredient action along the algebra map.
The priority keeps this presentation ahead of generic natural and integer scalar actions. -/
noncomputable instance (priority := 1100) : Module R (Dual R H M) :=
  Module.compHom (Dual R H M) (algebraMap R H)

/-- The contragredient module is compatible with its base scalar action. -/
instance : IsScalarTower R H (Dual R H M) := IsScalarTower.of_compHom R H (Dual R H M)

/-- The underlying `R`-linear identification with the native dual. -/
noncomputable def dualEquiv : Dual R H M ≃ₗ[R] Module.Dual R M :=
  let e : Dual R H M ≃+ Module.Dual R M := AddEquiv.refl _
  e.toLinearEquiv fun r φ => LinearMap.congr_fun ((Algebra.lsmul R R M).hopfDual.commutes r) φ

/-- An element of `H` acts on a functional by precomposition with the action of its
antipode. -/
@[simp]
theorem dualEquiv_smul_apply (h : H) (φ : Dual R H M) (m : M) :
    dualEquiv R H M (h • φ) m = dualEquiv R H M φ (HopfAlgebra.antipode R h • m) := (rfl)

/-- Two elements of the contragredient agree if their underlying functionals agree pointwise. -/
@[ext]
theorem Dual.ext {R H M : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    [AddCommMonoid M] [Module R M] [Module H M] [IsScalarTower R H M]
    {φ ψ : Dual R H M} (h : ∀ m, dualEquiv R H M φ m = dualEquiv R H M ψ m) : φ = ψ :=
  (dualEquiv R H M).injective (LinearMap.ext h)

/-- The contragredient module is finite over the base when the native dual is. -/
instance [Module.Finite R (Module.Dual R M)] : Module.Finite R (Dual R H M) :=
  Module.Finite.equiv (dualEquiv R H M).symm

/-- The contragredient is projective over the base when the native dual is. -/
instance [Module.Projective R (Module.Dual R M)] : Module.Projective R (Dual R H M) :=
  Module.Projective.of_equiv (dualEquiv R H M).symm

end Action

section Transpose

variable [Semiring H] [HopfAlgebra R H] [Module H M] [IsScalarTower R H M]
variable {N P : Type*} [AddCommMonoid N] [Module R N] [Module H N] [IsScalarTower R H N]
  [AddCommMonoid P] [Module R P] [Module H P] [IsScalarTower R H P]

variable {M}

/-- Transposition of an intertwiner, as an intertwiner between contragredient modules
in the reverse direction. -/
noncomputable def dualTranspose (f : M →ₗ[H] N) : Dual R H N →ₗ[H] Dual R H M :=
  { (dualEquiv R H M).symm.toLinearMap ∘ₗ (f.restrictScalars R).dualMap ∘ₗ
      (dualEquiv R H N).toLinearMap with
    map_smul' a φ := by
      apply (dualEquiv R H M).injective
      exact LinearMap.hopfDual_intertwines (f.restrictScalars R) a
        (fun m => f.map_smul _ m) (dualEquiv R H N φ) }

/-- Transposition is precomposition on the underlying functionals. -/
@[simp]
theorem dualEquiv_dualTranspose_apply (f : M →ₗ[H] N) (φ : Dual R H N) (m : M) :
    dualEquiv R H M (dualTranspose R H f φ) m = dualEquiv R H N φ (f m) := by
  simp [dualTranspose]

/-- Transposition reverses composition of intertwiners. -/
@[simp]
theorem dualTranspose_comp (f : M →ₗ[H] N) (g : N →ₗ[H] P) :
    dualTranspose R H (g ∘ₗ f) = dualTranspose R H f ∘ₗ dualTranspose R H g := by
  ext φ m
  simp

/-- Transposition preserves the identity intertwiner. -/
@[simp]
theorem dualTranspose_id : dualTranspose R H (LinearMap.id : M →ₗ[H] M) = LinearMap.id := by
  ext φ m
  simp

/-- A module equivalence induces an equivalence of contragredients in the reverse direction. -/
noncomputable def dualCongr (e : M ≃ₗ[H] N) : Dual R H N ≃ₗ[H] Dual R H M :=
  LinearEquiv.ofLinearMap (dualTranspose R H e.toLinearMap)
    (dualTranspose R H e.symm.toLinearMap)
    (by rw [← dualTranspose_comp]; simp)
    (by rw [← dualTranspose_comp]; simp)

/-- The underlying map of a contragredient equivalence is transposition. -/
@[simp]
theorem toLinearMap_dualCongr (e : M ≃ₗ[H] N) :
    (dualCongr R H e).toLinearMap = dualTranspose R H e.toLinearMap := (rfl)

/-- Inverting a contragredient equivalence transposes the inverse equivalence. -/
@[simp]
theorem dualCongr_symm (e : M ≃ₗ[H] N) :
    (dualCongr R H e).symm = dualCongr R H e.symm := (rfl)

/-- A contragredient equivalence is precomposition on the underlying functionals. -/
@[simp]
theorem dualEquiv_dualCongr_apply (e : M ≃ₗ[H] N) (φ : Dual R H N) (m : M) :
    dualEquiv R H M (dualCongr R H e φ) m = dualEquiv R H N φ (e m) :=
  dualEquiv_dualTranspose_apply R H e.toLinearMap φ m

end Transpose

section Evaluation

variable [Semiring H] [HopfAlgebra R H] [Module H M] [IsScalarTower R H M]

/-- On a pure tensor, the action of `t : H ⊗ H` followed by contraction is contraction after
`mul' ((S ⊗ 1) t)` acts on the vector. -/
private theorem contractLeft_tensorPairAction (t : H ⊗[R] H) (φ : Dual R H M) (m : M) :
    contractLeft R M (TensorProduct.map (dualEquiv R H M).toLinearMap LinearMap.id
        (tensorPairAction R (Dual R H M) M t (φ ⊗ₜ[R] m))) =
      dualEquiv R H M φ
        (LinearMap.mul' R H ((HopfAlgebra.antipode R).rTensor H t) • m) := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu, add_smul]
  | tmul a b => simp [mul_smul]

/-- The underlying `R`-linear contraction of the dual against the module. -/
private noncomputable def dualEvalAux : Tensor R H (Dual R H M) M →ₗ[R] Trivial R H :=
  (trivialEquiv R H).symm.toLinearMap ∘ₗ contractLeft R M ∘ₗ
    TensorProduct.map (dualEquiv R H M).toLinearMap LinearMap.id ∘ₗ
      (tensorEquiv R H (Dual R H M) M).toLinearMap

private theorem dualEvalAux_tmul (φ : Dual R H M) (m : M) :
    dualEvalAux R H M (tmul R H φ m) = (trivialEquiv R H).symm (dualEquiv R H M φ m) := by
  simp [dualEvalAux]

private theorem dualEvalAux_smul (h : H) (x : Tensor R H (Dual R H M) M) :
    dualEvalAux R H M (h • x) = h • dualEvalAux R H M x := by
  induction x using Tensor.inductionOn with
  | hadd x y hx hy => simp only [smul_add, map_add, hx, hy]
  | htmul φ m =>
    apply (trivialEquiv R H).injective
    have := contractLeft_tensorPairAction R H M (Coalgebra.comul h) φ m
    simp only [HopfAlgebra.mul_antipode_rTensor_comul_apply, algebraMap_smul,
      LinearMap.map_smul_of_tower] at this
    simpa [dualEvalAux, tensorAction_apply, dualEvalAux_tmul] using this

/-- Contraction of the contragredient against the module, `φ ⊗ m ↦ φ m`. It is `H`-linear for
the coproduct action by the antipode identity `S(h₁) h₂ = ε(h) 1`. -/
noncomputable def dualEval : Tensor R H (Dual R H M) M →ₗ[H] Trivial R H where
  __ := dualEvalAux R H M
  map_smul' := dualEvalAux_smul R H M

/-- Evaluation applies the functional to the vector. -/
@[simp]
theorem dualEval_tmul (φ : Dual R H M) (m : M) :
    dualEval R H M (tmul R H φ m) = (trivialEquiv R H).symm (dualEquiv R H M φ m) :=
  dualEvalAux_tmul R H M φ m

/-- Compatible contragredient coordinates preserve native evaluation under any intertwiner
 equivalences. Only the transpose identity is needed. -/
theorem dualEval_tmul_of_dualTranspose_comp
    {N M' N' : Type*}
    [AddCommMonoid N] [Module R N] [Module H N] [IsScalarTower R H N]
    [AddCommMonoid M'] [Module H M']
    [AddCommMonoid N'] [Module H N']
    (e : M ≃ₗ[H] N) (s : M' ≃ₗ[H] N')
    (L : N' ≃ₗ[H] Dual R H M) (Rd : M' ≃ₗ[H] Dual R H N)
    (h : (dualTranspose R H e.toLinearMap).comp Rd.toLinearMap =
      L.toLinearMap.comp s.toLinearMap) (x : M') (y : M) :
    dualEval R H N (tmul R H (Rd x) (e y)) =
      dualEval R H M (tmul R H (L (s x)) y) := by
  apply (trivialEquiv R H).injective
  simp only [dualEval_tmul, LinearEquiv.apply_symm_apply]
  have hx := LinearMap.congr_fun h x
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    dualEquiv_dualTranspose_apply] using congrArg (fun φ => dualEquiv R H M φ y) hx

end Evaluation

section UnitEvaluation

variable [Semiring H] [HopfAlgebra R H] [Module H M] [IsScalarTower R H M]
  [Module.IsReflexive R M]

/-- If the unit `g` implements the square of the antipode, `S²(a) = g a g⁻¹`, then
`m ↦ (φ ↦ φ(g m))` is an `H`-linear equivalence of a reflexive module with its double
contragredient. Its underlying linear equivalence is `AlgHom.unitEvalEquiv`. -/
noncomputable def unitEvalEquiv (g : Hˣ)
    (hg : ∀ a : H, HopfAlgebra.antipode R (HopfAlgebra.antipode R a) = g * a * ↑g⁻¹) :
    M ≃ₗ[H] Dual R H (Dual R H M) :=
  { ((Algebra.lsmul R R M).unitEvalEquiv g).trans
      ((dualEquiv R H M).dualMap.trans (dualEquiv R H (Dual R H M)).symm) with
    map_smul' a m := by
      ext φ
      simp [hg, mul_smul, ← Units.smul_def] }

/-- The double-contragredient comparison sends `m` to the functional `φ ↦ φ(g m)`. -/
@[simp]
theorem dualEquiv_unitEvalEquiv_apply (g : Hˣ)
    (hg : ∀ a : H, HopfAlgebra.antipode R (HopfAlgebra.antipode R a) = g * a * ↑g⁻¹) (m : M)
    (φ : Dual R H M) :
    dualEquiv R H (Dual R H M) (unitEvalEquiv R H M g hg m) φ =
      dualEquiv R H M φ ((g : H) • m) := by
  simp [unitEvalEquiv]

end UnitEvaluation

section Coevaluation

variable [Semiring H] [HopfAlgebra R H] [Module H M] [IsScalarTower R H M]
  [Module.Projective R M] [Module.Finite R M]

/-- The coevaluation tensor transported into the coproduct tensor product with the
contragredient. Swapping its native factors with `TensorProduct.comm` gives the tensor
in `M* ⊗ M` that `dualTensorHomEquiv` sends to `id`. -/
private noncomputable def coevalVec : Tensor R H M (Dual R H M) :=
  (tensorEquiv R H M (Dual R H M)).symm
    (TensorProduct.map LinearMap.id (dualEquiv R H M).symm.toLinearMap
      (coevaluationTensor R M))

omit [Module.Projective R M] [Module.Finite R M] in
/-- A pure element `a ⊗ b` of `H ⊗ H` acts on the image of the native tensor product with the
dual by `a` on vectors and by the transpose of the action of `S(b)` on functionals. -/
private theorem tensorPairAction_map_dualEquiv_symm (a b : H)
    (y : M ⊗[R] Module.Dual R M) :
    tensorPairAction R M (Dual R H M) (a ⊗ₜ[R] b)
        (TensorProduct.map LinearMap.id (dualEquiv R H M).symm.toLinearMap y) =
      TensorProduct.map LinearMap.id (dualEquiv R H M).symm.toLinearMap
        (TensorProduct.map (Algebra.lsmul R R M a)
          (Algebra.lsmul R R M (HopfAlgebra.antipode R b)).dualMap y) := by
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul m ψ =>
    have hψ : b • (dualEquiv R H M).symm ψ =
        (dualEquiv R H M).symm ((Algebra.lsmul R R M (HopfAlgebra.antipode R b)).dualMap ψ) := by
      ext w
      simp
    simp [hψ]

/-- The canonical tensor is invariant: `H` acts on it through the counit. -/
private theorem smul_coevalVec (h : H) :
    h • coevalVec R H M = Coalgebra.counit (R := R) h • coevalVec R H M := by
  -- Under the native identification, the action of `t : H ⊗ H` on the canonical tensor is the
  -- action of `mul' ((1 ⊗ S) t)` on its vector factor, by dinaturality of coevaluation.
  have key (t : H ⊗[R] H) :
      tensorPairAction R M (Dual R H M) t
          (TensorProduct.map LinearMap.id (dualEquiv R H M).symm.toLinearMap
            (coevaluationTensor R M)) =
        TensorProduct.map LinearMap.id (dualEquiv R H M).symm.toLinearMap
          ((Algebra.lsmul R R M
            (LinearMap.mul' R H ((HopfAlgebra.antipode R).lTensor H t))).rTensor _
              (coevaluationTensor R M)) := by
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu, LinearMap.rTensor_add]
    | tmul a b =>
      rw [tensorPairAction_map_dualEquiv_symm]
      congr 1
      rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
        ← LinearMap.rTensor_coevaluationTensor,
        ← LinearMap.rTensor_comp_apply]
      simp [map_mul, Module.End.mul_eq_comp]
  apply (tensorEquiv R H M (Dual R H M)).injective
  simp [coevalVec, tensorAction_apply, key, Module.algebraMap_end_eq_smul_id]

/-- The underlying `R`-linear coevaluation into the coproduct tensor product with the
contragredient. -/
private noncomputable def dualCoevalAux : Trivial R H →ₗ[R] Tensor R H M (Dual R H M) :=
  (LinearMap.toSpanSingleton R _ (coevalVec R H M)) ∘ₗ (trivialEquiv R H).toLinearMap

private theorem dualCoevalAux_apply (r : Trivial R H) :
    dualCoevalAux R H M r = trivialEquiv R H r • coevalVec R H M := (rfl)

private theorem dualCoevalAux_smul (h : H) (r : Trivial R H) :
    dualCoevalAux R H M (h • r) = h • dualCoevalAux R H M r := by
  rw [dualCoevalAux_apply, dualCoevalAux_apply, trivialEquiv_smul, smul_comm h, smul_coevalVec,
    smul_smul, mul_comm]

/-- The coevaluation `r ↦ r • c` of a finite projective module into the coproduct tensor product
with its contragredient. After `TensorProduct.comm` swaps the native factors of `c`,
`dualTensorHomEquiv` sends it to `id`. The antipode identity `h₁ S(h₂) = ε(h) 1` and
dinaturality of coevaluation give `H`-linearity. -/
noncomputable def dualCoeval : Trivial R H →ₗ[H] Tensor R H M (Dual R H M) where
  __ := dualCoevalAux R H M
  map_smul' := dualCoevalAux_smul R H M

/-- On the native tensor product, coevaluation sends `r` to `r` times
`TauCeti.coevaluationTensor R M`. After swapping the factors with `TensorProduct.comm`,
`dualTensorHomEquiv` sends this multiple to `r • id`. -/
theorem dualCoeval_apply (r : Trivial R H) :
    dualCoeval R H M r =
      (tensorEquiv R H M (Dual R H M)).symm
        (TensorProduct.map LinearMap.id (dualEquiv R H M).symm.toLinearMap
          (trivialEquiv R H r • coevaluationTensor R M)) := by
  simp [dualCoeval, dualCoevalAux, coevalVec]

/-- **Dinaturality of `dualCoeval`.** Applying an intertwiner `f : M →ₗ[H] N` on the vector factor
of coevaluation for `M` equals applying `dualTranspose R H f` on the dual factor of coevaluation
for `N`. -/
theorem tensorMap_left_comp_dualCoeval
    {N : Type*} [AddCommMonoid N] [Module R N] [Module H N] [IsScalarTower R H N]
    [Module.Projective R N] [Module.Finite R N] (f : M →ₗ[H] N) :
    tensorMap R H f LinearMap.id ∘ₗ dualCoeval R H M =
      tensorMap R H LinearMap.id (dualTranspose R H f) ∘ₗ dualCoeval R H N := by
  have hd : (dualTranspose R H f).restrictScalars R ∘ₗ (dualEquiv R H N).symm.toLinearMap =
      (dualEquiv R H M).symm.toLinearMap ∘ₗ (f.restrictScalars R).dualMap := by
    ext φ m
    simp
  ext r
  apply (tensorEquiv R H N (Dual R H M)).injective
  simp only [LinearMap.comp_apply, tensorEquiv_tensorMap, dualCoeval_apply,
    LinearEquiv.apply_symm_apply, TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp,
    LinearMap.restrictScalars_id, map_smul, hd]
  congr 1
  simpa only [LinearMap.map_rTensor, LinearMap.map_lTensor, LinearMap.id_comp] using
    congrArg (TensorProduct.map (LinearMap.id : N →ₗ[R] N)
      (dualEquiv R H M).symm.toLinearMap) (f.restrictScalars R).rTensor_coevaluationTensor

/-- Coevaluation is preserved by a module equivalence on vectors and inverse
transposition on contragredients. -/
theorem tensorMap_comp_dualCoeval
    {N : Type*} [AddCommMonoid N] [Module R N] [Module H N] [IsScalarTower R H N]
    [Module.Projective R N] [Module.Finite R N] (e : M ≃ₗ[H] N) :
    tensorMap R H e.toLinearMap (dualTranspose R H e.symm.toLinearMap) ∘ₗ
      dualCoeval R H M = dualCoeval R H N := by
  calc tensorMap R H e.toLinearMap (dualTranspose R H e.symm.toLinearMap) ∘ₗ dualCoeval R H M
      = (tensorMap R H LinearMap.id (dualTranspose R H e.symm.toLinearMap) ∘ₗ
          tensorMap R H e.toLinearMap LinearMap.id) ∘ₗ dualCoeval R H M := by
        rw [← tensorMap_comp, LinearMap.id_comp, LinearMap.comp_id]
    _ = tensorMap R H LinearMap.id (dualTranspose R H e.symm.toLinearMap) ∘ₗ
          (tensorMap R H LinearMap.id (dualTranspose R H e.toLinearMap) ∘ₗ dualCoeval R H N) := by
        rw [LinearMap.comp_assoc, tensorMap_left_comp_dualCoeval]
    _ = dualCoeval R H N := by
        rw [← LinearMap.comp_assoc, ← tensorMap_comp, ← dualTranspose_comp]
        simp

/-- Compatible contragredient coordinates preserve native coevaluation under arbitrary
intertwiner equivalences of finite projective modules. -/
theorem tensorMap_comp_dualCoeval_of_dualTranspose_comp
    {N M' N' : Type*}
    [AddCommMonoid N] [Module R N] [Module H N] [IsScalarTower R H N]
    [Module.Projective R N] [Module.Finite R N]
    [AddCommMonoid M'] [Module R M'] [Module H M'] [IsScalarTower R H M']
    [AddCommMonoid N'] [Module R N'] [Module H N'] [IsScalarTower R H N']
    (e : M ≃ₗ[H] N) (s : M' ≃ₗ[H] N')
    (L : N' ≃ₗ[H] Dual R H M) (Rd : M' ≃ₗ[H] Dual R H N)
    (h : (dualTranspose R H e.toLinearMap).comp Rd.toLinearMap =
      L.toLinearMap.comp s.toLinearMap) :
    (tensorMap R H e.toLinearMap s.symm.toLinearMap).comp
      ((tensorMap R H LinearMap.id L.symm.toLinearMap).comp (dualCoeval R H M)) =
    (tensorMap R H LinearMap.id Rd.symm.toLinearMap).comp (dualCoeval R H N) := by
  have hd : s.symm.toLinearMap.comp L.symm.toLinearMap =
      Rd.symm.toLinearMap.comp (dualTranspose R H e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro φ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    apply Rd.injective
    simp only [LinearEquiv.apply_symm_apply]
    apply (dualCongr R H e).injective
    have hx := LinearMap.congr_fun h (s.symm (L.symm φ))
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, ← toLinearMap_dualCongr, ← dualCongr_symm] using hx
  rw [← LinearMap.comp_assoc, ← tensorMap_comp, LinearMap.comp_id, hd]
  simpa only [← LinearMap.comp_assoc, ← tensorMap_comp, LinearMap.id_comp] using congrArg
    (fun f => (tensorMap R H LinearMap.id Rd.symm.toLinearMap).comp f)
    (tensorMap_comp_dualCoeval R H M e)

/-- In any finite basis `b` of `M`, coevaluation sends `r` to the sum `∑ i, (r • b i) ⊗ b^i`. -/
theorem dualCoeval_apply_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι R M)
    (r : Trivial R H) :
    dualCoeval R H M r =
      ∑ i : ι,
        tmul R H (trivialEquiv R H r • b i) ((dualEquiv R H M).symm (b.coord i)) := by
  rw [dualCoeval_apply, b.coevaluationTensor_eq_sum]
  simp [Finset.smul_sum, TensorProduct.smul_tmul']

/-- **First zigzag identity.** Coevaluation on the right of a functional, followed by
reassociation and evaluation, returns the functional. -/
theorem lid_comp_dualEval_assoc_dualCoeval :
    (lid R H (Dual R H M)).toLinearMap ∘ₗ tensorMap R H (dualEval R H M) LinearMap.id ∘ₗ
        (assoc R H (Dual R H M) M (Dual R H M)).symm.toLinearMap ∘ₗ
          tensorMap R H LinearMap.id (dualCoeval R H M) =
      (rid R H (Dual R H M)).toLinearMap := by
  ext φ r m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorMap_tmul, LinearMap.id_apply,
    rid_tmul, dualCoeval_apply]
  have key (y : M ⊗[R] Module.Dual R M) :
      dualEquiv R H M (lid R H (Dual R H M) (tensorMap R H (dualEval R H M) LinearMap.id
        ((assoc R H (Dual R H M) M (Dual R H M)).symm
          (tmul R H φ ((tensorEquiv R H M (Dual R H M)).symm
            (TensorProduct.map LinearMap.id (dualEquiv R H M).symm.toLinearMap y)))))) m =
        dualEquiv R H M φ (dualTensorHom R M M (TensorProduct.comm R _ _ y) m) := by
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, tmul_add, LinearMap.add_apply, hy, hz]
    | tmul m' ψ => simp [mul_comm]
  rw [key]
  simp

/-- **Second zigzag identity.** Coevaluation on the left of a vector, followed by
reassociation and evaluation, returns the vector. -/
theorem rid_comp_dualEval_assoc_dualCoeval :
    (rid R H M).toLinearMap ∘ₗ tensorMap R H LinearMap.id (dualEval R H M) ∘ₗ
        (assoc R H M (Dual R H M) M).toLinearMap ∘ₗ
          tensorMap R H (dualCoeval R H M) LinearMap.id =
      (lid R H M).toLinearMap := by
  ext r m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorMap_tmul, LinearMap.id_apply,
    lid_tmul, dualCoeval_apply]
  have key (y : M ⊗[R] Module.Dual R M) :
      rid R H M (tensorMap R H LinearMap.id (dualEval R H M)
        (assoc R H M (Dual R H M) M
          (tmul R H ((tensorEquiv R H M (Dual R H M)).symm
            (TensorProduct.map LinearMap.id (dualEquiv R H M).symm.toLinearMap y)) m))) =
        dualTensorHom R M M (TensorProduct.comm R _ _ y) m := by
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, add_tmul, LinearMap.add_apply, hy, hz]
    | tmul m' ψ => simp
  rw [key]
  simp

end Coevaluation

end TauCeti.BialgebraModule
