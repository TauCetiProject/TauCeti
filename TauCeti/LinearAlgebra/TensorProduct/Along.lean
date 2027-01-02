/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Extension of scalars along a ring homomorphism

For a ring homomorphism `f : A →+* B` and an `A`-module `M`, the extension of scalars of `M`
along `f` is `B ⊗[A] M` for the `A`-algebra structure `f.toAlgebra` on `B`, written
`B ⊗[A, f] M` in the docstrings. Installing `f.toAlgebra` as an instance is not possible in
general: when `B = A` and `f` is not the identity it competes with `Algebra.id`, and on
`A ⊗[A] M` the `A`-module structure acting on the left factor competes with the one acting
through the base ring. The type synonym `TauCeti.TensorAlong f M` keeps `f.toAlgebra` local and
carries only the `B`-module structure through the left factor, together with the `B`-module
topology when `B` is a topological semiring.

## Main definitions

* `TauCeti.TensorAlong f M`: the extension of scalars `B ⊗[A, f] M` as a `B`-module.
* `TauCeti.TensorAlong.tmul`: the pure tensor `b ⊗ m`.
* `TauCeti.TensorAlong.basis`: the basis `1 ⊗ b i` extending a basis `b` of `M`.
* `TauCeti.TensorAlong.liftAddHom`: the lift of a biadditive map balanced along `f`.
* `TauCeti.TensorAlong.includeRight`: the tautological `f`-semilinear map `m ↦ 1 ⊗ m`.
* `TauCeti.TensorAlong.lift`, `TauCeti.TensorAlong.liftEquiv`: the `B`-linear map out of
  `B ⊗[A, f] M` induced by an `f`-semilinear map out of `M`, and the resulting `B`-linear
  equivalence `(M →ₛₗ[f] N) ≃ₗ[B] (B ⊗[A, f] M →ₗ[B] N)`.
* `TauCeti.TensorAlong.map`: functoriality in `A`-linear maps.
* `TauCeti.TensorAlong.untwistEquiv`: for bijective `f`, the additive isomorphism
  `B ⊗[A, f] M ≃+ M` inverting `includeRight`.
* `TauCeti.TensorAlong.rid`: the `B`-linear isomorphism `B ⊗[A, f] A ≃ B`, `b ⊗ a ↦ b * f a`.
* `TauCeti.TensorAlong.algebraMapEquiv`: extension of scalars along `algebraMap A B` is
  `B ⊗[A] M`.

## Main statements

* `TauCeti.TensorAlong.inductionOn`: induction over sums of pure tensors.
* `TauCeti.TensorAlong.ext`: `B`-linear maps out of `B ⊗[A, f] M` agree once they agree on the
  tensors `1 ⊗ m`.
* `TauCeti.TensorAlong.span_range_includeRight`: the tensors `1 ⊗ m` span `B ⊗[A, f] M`.
* `TauCeti.TensorAlong.lift_includeRight_eq_id`: lifting `includeRight` gives the identity map.
* `TauCeti.TensorAlong.addHom_ext`: additive maps out of `B ⊗[A, f] M` agree once they agree on
  pure tensors.
* `TauCeti.TensorAlong.nontrivial`: for faithfully flat `f` and `M ≠ 0`, `B ⊗[A, f] M` is nonzero.
* `TauCeti.TensorAlong.untwistEquiv_smul`: for bijective `f`, in the same-vector model of
  `B ⊗[A, f] M` the scalar `b` acts on `M` as `f⁻¹ b`.
* `TauCeti.TensorAlong.rank_eq`, `TauCeti.TensorAlong.finrank_eq`: extension of scalars along an
  endomorphism of `A` preserves the rank of a free module. For the Frobenius `φ` of a perfect
  field `k` of characteristic `p`, `k ⊗[k, φ] W` is the Frobenius twist `W^(p)` of a `k`-vector
  space `W`, and it has the dimension of `W`.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

variable {A B : Type*} [CommSemiring A] [CommSemiring B]

/-- **Extension of scalars along a ring homomorphism.** For `f : A →+* B` and an `A`-module `M`,
`TensorAlong f M` is `B ⊗[A] M` for the `A`-algebra structure `f.toAlgebra` on `B`, a `B`-module
through the left factor. The type synonym keeps the `A`-algebra structure on `B` local, which
matters when `B = A` and `f` is not the identity. It is `implicit_reducible`, like Mathlib's
`DirectSum`, so that the additive group and monoid structures agree during instance search. -/
@[expose, implicit_reducible]
def TensorAlong (f : A →+* B) (M : Type*) [AddCommMonoid M] [Module A M] : Type _ :=
  letI := f.toAlgebra
  B ⊗[A] M

namespace TensorAlong

section Instances

variable (f : A →+* B) (M : Type*) [AddCommMonoid M] [Module A M]

instance instAddCommMonoid : AddCommMonoid (TensorAlong f M) :=
  letI := f.toAlgebra
  (inferInstance : AddCommMonoid (B ⊗[A] M))

instance instModule : Module B (TensorAlong f M) :=
  letI := f.toAlgebra
  (inferInstance : Module B (B ⊗[A] M))

instance instModuleFinite [Module.Finite A M] : Module.Finite B (TensorAlong f M) :=
  letI := f.toAlgebra
  (inferInstance : Module.Finite B (B ⊗[A] M))

instance instModuleFree [Module.Free A M] : Module.Free B (TensorAlong f M) :=
  letI := f.toAlgebra
  (inferInstance : Module.Free B (B ⊗[A] M))

instance instModuleProjective [Module.Projective A M] : Module.Projective B (TensorAlong f M) :=
  letI := f.toAlgebra
  (inferInstance : Module.Projective B (B ⊗[A] M))

instance instModuleInvertible [Module.Invertible A M] : Module.Invertible B (TensorAlong f M) :=
  letI := f.toAlgebra
  (inferInstance : Module.Invertible B (B ⊗[A] M))

/-- `TensorAlong f M` carries its `B`-module topology. -/
instance instTopologicalSpace [TopologicalSpace B] : TopologicalSpace (TensorAlong f M) :=
  moduleTopology B (TensorAlong f M)

instance instIsModuleTopology [TopologicalSpace B] : IsModuleTopology B (TensorAlong f M) :=
  ⟨rfl⟩

end Instances

instance instAddCommGroup {B : Type*} [CommRing B] (f : A →+* B) (M : Type*) [AddCommMonoid M]
    [Module A M] : AddCommGroup (TensorAlong f M) :=
  letI := f.toAlgebra
  (inferInstance : AddCommGroup (B ⊗[A] M))

/-- The extension of scalars of a nonzero module along a faithfully flat ring homomorphism is
nonzero. -/
theorem nontrivial {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B} (hf : f.FaithfullyFlat)
    (M : Type*) [AddCommGroup M] [Module A M] [Nontrivial M] : Nontrivial (TensorAlong f M) :=
  letI := f.toAlgebra
  have : Module.FaithfullyFlat A B :=
    RingHom.faithfullyFlat_algebraMap_iff.1 (by rwa [RingHom.algebraMap_toAlgebra])
  (inferInstance : Nontrivial (B ⊗[A] M))

variable {f : A →+* B} {M : Type*} [AddCommMonoid M] [Module A M]

/-- The pure tensor `b ⊗ m` in `B ⊗[A, f] M`. -/
def tmul (b : B) (m : M) : TensorAlong f M :=
  letI := f.toAlgebra
  b ⊗ₜ[A] m

/-- `tmul b m` is the pure tensor `b ⊗ₜ[A] m` of `B ⊗[A] M` for `f.toAlgebra`. -/
theorem tmul_def (b : B) (m : M) :
    (tmul b m : TensorAlong f M) = (letI := f.toAlgebra; (b ⊗ₜ[A] m : B ⊗[A] M)) :=
  (rfl)

@[simp]
theorem zero_tmul (m : M) : tmul (0 : B) m = (0 : TensorAlong f M) :=
  letI := f.toAlgebra
  TensorProduct.zero_tmul B m

@[simp]
theorem tmul_zero (b : B) : tmul b (0 : M) = (0 : TensorAlong f M) :=
  letI := f.toAlgebra
  TensorProduct.tmul_zero M b

theorem add_tmul (b b' : B) (m : M) :
    (tmul (b + b') m : TensorAlong f M) = tmul b m + tmul b' m :=
  letI := f.toAlgebra
  TensorProduct.add_tmul b b' m

theorem tmul_add (b : B) (m m' : M) :
    (tmul b (m + m') : TensorAlong f M) = tmul b m + tmul b m' :=
  letI := f.toAlgebra
  TensorProduct.tmul_add b m m'

/-- Scalars whose action on `B ⊗[A, f] M` factors through `B` act on the left factor. This covers
`S = B`, and any `S` acting by restriction of scalars from `B`. -/
@[simp]
theorem smul_tmul' {S : Type*} [SMul S B] [SMul S (TensorAlong f M)]
    [IsScalarTower S B (TensorAlong f M)] (s : S) (b : B) (m : M) :
    s • (tmul b m : TensorAlong f M) = tmul (s • b) m := by
  have h (c : B) : c • (tmul 1 m : TensorAlong f M) = tmul c m :=
    letI := f.toAlgebra
    (TensorProduct.tmul_eq_smul_one_tmul c m).symm
  rw [← h b, ← h (s • b), smul_assoc]

/-- Scalars of `A` move across the tensor sign through `f`. -/
theorem tmul_smul (b : B) (a : A) (m : M) :
    (tmul b (a • m) : TensorAlong f M) = tmul (f a * b) m :=
  letI := f.toAlgebra
  (TensorProduct.smul_tmul a b m).symm

/-- In an iterated extension of scalars, along `f` and then along `g : B →+* C`, scalars of `B` move
across the outer tensor sign through `g`. -/
theorem tmul_tmul {C : Type*} [CommSemiring C] {g : B →+* C} (c : C) (b : B) (m : M) :
    (tmul c (tmul b m) : TensorAlong g (TensorAlong f M)) = tmul (g b * c) (tmul 1 m) := by
  rw [← tmul_smul, smul_tmul', smul_eq_mul, mul_one]

/-- **Induction on `B ⊗[A, f] M`**: a property of pure tensors that is closed under sums holds
everywhere. -/
@[elab_as_elim]
theorem inductionOn {motive : TensorAlong f M → Prop} (x : TensorAlong f M)
    (tmul : ∀ (b : B) (m : M), motive (tmul b m))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x :=
  letI := f.toAlgebra
  TensorProduct.inductionOn (motive := motive) x tmul add

/-- `B`-linear maps out of `B ⊗[A, f] M` agree once they agree on the tensors `1 ⊗ m`. -/
@[ext]
theorem ext {N : Type*} [AddCommMonoid N] [Module B N] {φ ψ : TensorAlong f M →ₗ[B] N}
    (h : ∀ m : M, φ (tmul 1 m) = ψ (tmul 1 m)) : φ = ψ := by
  refine LinearMap.ext fun x => inductionOn x (fun b m => ?_) fun x y hx hy => by
    rw [map_add, map_add, hx, hy]
  rw [← mul_one b, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul, h]

variable (f) in
/-- The basis `1 ⊗ b i` of `B ⊗[A, f] M` extending a basis `b` of `M`. -/
def basis {ι : Type*} (b : Module.Basis ι A M) : Module.Basis ι B (TensorAlong f M) :=
  letI := f.toAlgebra
  Algebra.TensorProduct.basis B b

/-- `basis f b` is Mathlib's base-changed basis `Algebra.TensorProduct.basis B b` for
`f.toAlgebra`. -/
theorem basis_def {ι : Type*} (b : Module.Basis ι A M) :
    basis f b = (letI := f.toAlgebra; Algebra.TensorProduct.basis B b) :=
  (rfl)

@[simp]
theorem basis_apply {ι : Type*} (b : Module.Basis ι A M) (i : ι) :
    basis f b i = tmul 1 (b i) :=
  letI := f.toAlgebra
  Algebra.TensorProduct.basis_apply b i

/-- The coordinates of `c ⊗ m` in the base-changed basis are `c` times the images under `f` of
the coordinates of `m`. -/
@[simp]
theorem basis_repr_tmul {ι : Type*} (b : Module.Basis ι A M) (c : B) (m : M) :
    (basis f b).repr (tmul c m) = c • Finsupp.mapRange f (map_zero f) (b.repr m) :=
  letI := f.toAlgebra
  Algebra.TensorProduct.basis_repr_tmul b c m

section Lift

variable (f M) in
/-- The biadditive map `(b, m) ↦ b ⊗ m` into `B ⊗[A, f] M`: Mathlib's `TensorProduct.mk` for
`f.toAlgebra`, as an additive map. -/
def mkAddHom : B →+ M →+ TensorAlong f M :=
  letI := f.toAlgebra
  (LinearMap.toAddMonoidHom'.comp (TensorProduct.mk A B M).toAddMonoidHom :
    B →+ M →+ B ⊗[A] M)

@[simp]
theorem mkAddHom_apply (b : B) (m : M) : mkAddHom f M b m = tmul b m :=
  (rfl)

variable {P : Type*} [AddCommMonoid P]

variable (f) in
/-- **The universal property of `B ⊗[A, f] M` for additive maps**: a biadditive map `φ` that is
balanced along `f`, `φ (f a * b) m = φ b (a • m)`, lifts to `B ⊗[A, f] M`. This is
`TensorProduct.liftAddHom` for `f.toAlgebra`. -/
def liftAddHom (φ : B →+ M →+ P) (hφ : ∀ (a : A) (b : B) (m : M), φ (f a * b) m = φ b (a • m)) :
    TensorAlong f M →+ P :=
  letI := f.toAlgebra
  TensorProduct.liftAddHom φ fun a b m => by rw [Algebra.smul_def]; exact hφ a b m

@[simp]
theorem liftAddHom_tmul (φ : B →+ M →+ P)
    (hφ : ∀ (a : A) (b : B) (m : M), φ (f a * b) m = φ b (a • m)) (b : B) (m : M) :
    liftAddHom f φ hφ (tmul b m) = φ b m :=
  letI := f.toAlgebra
  TensorProduct.liftAddHom_tmul _ _ b m

/-- Additive maps out of `B ⊗[A, f] M` agree once they agree on pure tensors: the uniqueness
half of the universal property `liftAddHom`. -/
@[ext]
theorem addHom_ext {φ ψ : TensorAlong f M →+ P}
    (h : ∀ (b : B) (m : M), φ (tmul b m) = ψ (tmul b m)) : φ = ψ :=
  AddMonoidHom.ext fun x => inductionOn x h fun x y hx hy => by rw [map_add, map_add, hx, hy]

end Lift

section Semilinear

variable (f M) in
/-- The tautological `f`-semilinear map `m ↦ 1 ⊗ m` from `M` to `B ⊗[A, f] M`. -/
def includeRight : M →ₛₗ[f] TensorAlong f M where
  toFun m := tmul 1 m
  map_add' := tmul_add 1
  map_smul' a m := by rw [tmul_smul, smul_tmul', smul_eq_mul]

@[simp]
theorem includeRight_apply (m : M) : includeRight f M m = tmul 1 m :=
  (rfl)

variable (f M) in
/-- The tensors `1 ⊗ m` span `B ⊗[A, f] M` over `B`. -/
theorem span_range_includeRight : Submodule.span B (Set.range (includeRight f M)) = ⊤ :=
  letI := f.toAlgebra
  span_one_tmul_eq_top (R := A) (A := B) (X := (_root_.id : M → M)) (by simp)

variable {N : Type*} [AddCommMonoid N] [Module B N]

/-- The `B`-linear map `B ⊗[A, f] M →ₗ[B] N` induced by an `f`-semilinear map `g : M →ₛₗ[f] N`,
sending `b ⊗ m` to `b • g m`. -/
def lift (g : M →ₛₗ[f] N) : TensorAlong f M →ₗ[B] N where
  toFun := liftAddHom f ((smulAddHom B N).compl₂ g.toAddMonoidHom) fun a b m ↦ by
    simp [mul_comm (f a), mul_smul]
  map_add' := map_add _
  map_smul' c x := by
    induction x using inductionOn with
    | tmul b m => simp [mul_smul]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

@[simp]
theorem lift_tmul (g : M →ₛₗ[f] N) (b : B) (m : M) : lift g (tmul b m) = b • g m := by
  simp [lift]

theorem lift_includeRight (g : M →ₛₗ[f] N) (m : M) : lift g (includeRight f M m) = g m := by
  simp

@[simp]
theorem lift_includeRight_eq_id : lift (includeRight f M) = LinearMap.id :=
  ext fun m ↦ by simp

/-- **The universal property of `B ⊗[A, f] M`.** The `f`-semilinear maps `M →ₛₗ[f] N` correspond
to the `B`-linear maps `B ⊗[A, f] M →ₗ[B] N`, by composition with `includeRight`. -/
def liftEquiv : (M →ₛₗ[f] N) ≃ₗ[B] (TensorAlong f M →ₗ[B] N) where
  toFun := lift
  map_add' g g' := ext fun m ↦ by simp
  map_smul' c g := ext fun m ↦ by simp
  invFun F := F.comp (includeRight f M)
  left_inv g := LinearMap.ext fun m ↦ lift_includeRight g m
  right_inv F := ext fun m ↦ by simp

@[simp]
theorem liftEquiv_apply (g : M →ₛₗ[f] N) : liftEquiv g = lift g :=
  (rfl)

@[simp]
theorem liftEquiv_symm_apply (F : TensorAlong f M →ₗ[B] N) :
    liftEquiv.symm F = F.comp (includeRight f M) :=
  (rfl)

section map

variable {M' M'' : Type*} [AddCommMonoid M'] [Module A M'] [AddCommMonoid M''] [Module A M'']

variable (f) in
/-- Extension of scalars along `f` is functorial: an `A`-linear map `g : M →ₗ[A] M'` induces
`B ⊗[A, f] M →ₗ[B] B ⊗[A, f] M'`, sending `b ⊗ m` to `b ⊗ g m`. This is Mathlib's
`LinearMap.baseChange` for `f.toAlgebra`. -/
def map (g : M →ₗ[A] M') : TensorAlong f M →ₗ[B] TensorAlong f M' :=
  letI := f.toAlgebra
  g.baseChange B

/-- `map f g` is Mathlib's base change `g.baseChange B` for `f.toAlgebra`. -/
theorem map_def (g : M →ₗ[A] M') : map f g = (letI := f.toAlgebra; g.baseChange B) :=
  (rfl)

/-- Extension of scalars along `f` is additive in the linear map. -/
@[simp]
theorem _root_.LinearMap.tensorAlongMap_add (g g' : M →ₗ[A] M') :
    map f (g + g') = map f g + map f g' :=
  letI := f.toAlgebra
  LinearMap.baseChange_add g g'

@[simp]
theorem map_tmul (g : M →ₗ[A] M') (b : B) (m : M) : map f g (tmul b m) = tmul b (g m) :=
  letI := f.toAlgebra
  LinearMap.baseChange_tmul g b m

@[simp]
theorem map_id : map f (LinearMap.id : M →ₗ[A] M) = LinearMap.id :=
  letI := f.toAlgebra
  LinearMap.baseChange_id

theorem map_comp (g : M →ₗ[A] M') (g' : M' →ₗ[A] M'') :
    map f (g' ∘ₗ g) = map f g' ∘ₗ map f g :=
  letI := f.toAlgebra
  LinearMap.baseChange_comp g g'

end map

section Bijective

/-- For bijective `f`, extension of scalars along `f` is `M` itself as an additive monoid,
inverting `includeRight`: `b ⊗ m ↦ f⁻¹ b • m`. Under this isomorphism `b` acts on `M` as `f⁻¹ b`
(`TauCeti.TensorAlong.untwistEquiv_smul`). -/
noncomputable def untwistEquiv (hf : Function.Bijective f) : TensorAlong f M ≃+ M where
  toFun := liftAddHom f
      ((smulAddHom A M).comp (RingEquiv.ofBijective f hf).symm.toAddMonoidHom) fun a b m ↦ by
    have ha : (RingEquiv.ofBijective f hf).symm (f a) = a :=
      (RingEquiv.ofBijective f hf).symm_apply_apply a
    simp [ha, mul_comm a, mul_smul]
  invFun := includeRight f M
  left_inv x := by
    induction x using inductionOn with
    | tmul b m =>
      simp [smul_tmul', ← RingEquiv.ofBijective_apply f hf]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  right_inv m := by simp
  map_add' := map_add _

@[simp]
theorem untwistEquiv_tmul (hf : Function.Bijective f) (b : B) (m : M) :
    untwistEquiv hf (tmul b m) = (RingEquiv.ofBijective f hf).symm b • m := by
  simp [untwistEquiv]

theorem untwistEquiv_includeRight (hf : Function.Bijective f) (m : M) :
    untwistEquiv hf (includeRight f M m) = m := by
  simp

@[simp]
theorem untwistEquiv_symm_apply (hf : Function.Bijective f) (m : M) :
    (untwistEquiv hf).symm m = includeRight f M m :=
  (rfl)

theorem includeRight_untwistEquiv (hf : Function.Bijective f) (x : TensorAlong f M) :
    includeRight f M (untwistEquiv hf x) = x :=
  (untwistEquiv hf).symm_apply_apply x

/-- For bijective `f`, the tautological map `M → B ⊗[A, f] M` is bijective. -/
theorem includeRight_bijective (hf : Function.Bijective f) :
    Function.Bijective (includeRight f M) :=
  Function.bijective_iff_has_inverse.2
    ⟨untwistEquiv hf, untwistEquiv_includeRight hf, includeRight_untwistEquiv hf⟩

/-- In the same-vector model of `B ⊗[A, f] M`, the scalar `b` acts on `M` as `f⁻¹ b`. -/
@[simp]
theorem untwistEquiv_smul (hf : Function.Bijective f) (c : B) (x : TensorAlong f M) :
    untwistEquiv hf (c • x) = (RingEquiv.ofBijective f hf).symm c • untwistEquiv hf x := by
  induction x using inductionOn with
  | tmul b m => simp [mul_smul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

end Bijective

end Semilinear

section Rank

variable {σ : A →+* A}

/-- Extension of scalars along an endomorphism of the scalars preserves the rank of a free
module. -/
theorem rank_eq [Module.Free A M] :
    Module.rank A (TensorAlong σ M) = Cardinal.lift (Module.rank A M) := by
  let b := Module.Free.chooseBasis A M
  have h := ((basis σ b).equiv b (Equiv.refl _)).lift_rank_eq
  rwa [Cardinal.lift_id', Cardinal.lift_umax] at h

/-- Extension of scalars along an endomorphism of the scalars preserves the finite rank of a free
module. -/
@[simp]
theorem finrank_eq [Module.Free A M] : Module.finrank A (TensorAlong σ M) = Module.finrank A M :=
  let b := Module.Free.chooseBasis A M
  ((basis σ b).equiv b (Equiv.refl _)).finrank_eq

end Rank

section Rid

variable (f) in
/-- Extension of scalars along `f` of the regular module `A` is `B`, by `b ⊗ a ↦ b * f a`: this
is Mathlib's `TensorProduct.AlgebraTensorModule.rid` for `f.toAlgebra`. -/
def rid : TensorAlong f A ≃ₗ[B] B :=
  letI := f.toAlgebra
  TensorProduct.AlgebraTensorModule.rid A B B

@[simp]
theorem rid_tmul (b : B) (a : A) : rid f (tmul b a) = b * f a :=
  mul_comm (f a) b

@[simp]
theorem rid_symm_apply (b : B) : (rid f).symm b = tmul b 1 :=
  (rfl)

/-- Under `rid`, the tautological map `A → B ⊗[A, f] A` is `f`. -/
theorem rid_includeRight (a : A) : rid f (includeRight f A a) = f a := by
  simp

end Rid

section AlgebraMap

variable [Algebra A B]

/-- The map `B ⊗[A] M → B ⊗[A, algebraMap A B] M` that is the identity on pure tensors. -/
private def toAlgebraMap : B ⊗[A] M →+ TensorAlong (algebraMap A B) M :=
  TensorProduct.liftAddHom (mkAddHom (algebraMap A B) M) fun a b m => by
    rw [mkAddHom_apply, mkAddHom_apply, tmul_smul, Algebra.smul_def]

/-- The map `B ⊗[A, algebraMap A B] M → B ⊗[A] M` that is the identity on pure tensors. -/
private def ofAlgebraMap : TensorAlong (algebraMap A B) M →+ B ⊗[A] M :=
  liftAddHom (algebraMap A B)
    (LinearMap.toAddMonoidHom'.comp (TensorProduct.mk A B M).toAddMonoidHom) fun a b m => by
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom'_apply,
        LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply, ← Algebra.smul_def,
        TensorProduct.smul_tmul]

private theorem toAlgebraMap_tmul (b : B) (m : M) :
    toAlgebraMap (b ⊗ₜ[A] m) = (tmul b m : TensorAlong (algebraMap A B) M) :=
  TensorProduct.liftAddHom_tmul _ _ b m

private theorem ofAlgebraMap_tmul (b : B) (m : M) :
    ofAlgebraMap (tmul b m : TensorAlong (algebraMap A B) M) = b ⊗ₜ[A] m :=
  liftAddHom_tmul _ _ b m

variable (A B M) in
/-- **Extension of scalars along `algebraMap A B` is `B ⊗[A] M`**: the `B`-linear equivalence
`B ⊗[A] M ≃ B ⊗[A, algebraMap A B] M` that is the identity on pure tensors. It is not the
identity map, because the `A`-module structure on `B` from `(algebraMap A B).toAlgebra` agrees
with the given one only propositionally. -/
def algebraMapEquiv : B ⊗[A] M ≃ₗ[B] TensorAlong (algebraMap A B) M :=
  AddEquiv.toLinearEquiv
    { toFun := toAlgebraMap
      invFun := ofAlgebraMap
      left_inv x := by
        induction x using TensorProduct.inductionOn with
        | tmul b m => rw [toAlgebraMap_tmul, ofAlgebraMap_tmul]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      right_inv x := by
        induction x using inductionOn with
        | tmul b m => rw [ofAlgebraMap_tmul, toAlgebraMap_tmul]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      map_add' := map_add _ }
    fun c x => by
      induction x using TensorProduct.inductionOn with
      | tmul b m =>
        simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, TensorProduct.smul_tmul', toAlgebraMap_tmul,
          smul_tmul', smul_eq_mul]
      | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

@[simp]
theorem algebraMapEquiv_tmul (b : B) (m : M) :
    algebraMapEquiv A B M (b ⊗ₜ[A] m) = tmul b m :=
  toAlgebraMap_tmul b m

@[simp]
theorem algebraMapEquiv_symm_tmul (b : B) (m : M) :
    (algebraMapEquiv A B M).symm (tmul b m) = b ⊗ₜ[A] m :=
  ofAlgebraMap_tmul b m

end AlgebraMap

end TensorAlong

end TauCeti
