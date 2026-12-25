/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Range
public import TauCeti.Combinatorics.SimpleGraph.Cohomology.Basic

/-!
# Cochains and first cohomology with coefficients in a module

`SimpleGraph.oneCochains` and `SimpleGraph.FirstCohomology` take a commutative group written
multiplicatively. For an additive group `A` the coefficient group is `Multiplicative A`, and the
additive group `Additive (G.oneCochains (Multiplicative A))` is the group of functions on darts
which change sign under reversal. When `A` is an `R`-module, this file gives these cochains their
pointwise `R`-module structure and the first cohomology `Additive (G.FirstCohomology
(Multiplicative A))` the induced quotient structure, so that the coboundary and the class map
become `R`-linear. Over a field these are the vector spaces of graph cochains and graph
cohomology used in the harmonic theory of metric graphs.

## Main definitions

* `SimpleGraph.oneCochainsValues`: the injective linear map sending an additive cochain to its
  values on darts.
* `SimpleGraph.coboundaryLinear`: the coboundary of a function on the vertices, as a linear map.
* `SimpleGraph.FirstCohomology.mkLinear`: the class map, as a linear map.

## Main results

* `SimpleGraph.mem_range_oneCochainsValues_iff`: a function on darts is the value function of
  a cochain exactly when reversing a dart negates its value.
* `SimpleGraph.FirstCohomology.ker_mkLinear`: the kernel of the class map is the range of the
  coboundary.

## References

A. Besser, *p-adic heights and Vologodsky integration*, Definitions 4.1–4.3,
https://arxiv.org/abs/1711.06957v1, for graph cochains and cohomology over a field.
-/

public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) (R A : Type*) [Semiring R] [AddCommGroup A]
  [Module R A]

/-- Additive cochains form an `R`-module under pointwise scalar multiplication of the values on
darts. -/
instance : SMul R (Additive (G.oneCochains (Multiplicative A))) where
  smul r σ := .ofMul ⟨fun d ↦ .ofAdd (r • ((σ.toMul : G.Dart → Multiplicative A) d).toAdd),
    mem_oneCochains_iff.2 fun d ↦ by simp [smul_neg]⟩

variable {G A} in
/-- Two additive cochains are equal when their values agree on every dart. -/
@[ext]
theorem oneCochains_additive_ext {σ τ : Additive (G.oneCochains (Multiplicative A))}
    (h : ∀ d, ((σ.toMul : G.Dart → Multiplicative A) d).toAdd =
      ((τ.toMul : G.Dart → Multiplicative A) d).toAdd) : σ = τ :=
  Additive.toMul.injective <| Subtype.ext <| funext fun d ↦ Multiplicative.toAdd.injective (h d)

instance : Module R (Additive (G.oneCochains (Multiplicative A))) :=
  Function.Injective.module R
    { toFun σ d := ((σ.toMul : G.Dart → Multiplicative A) d).toAdd
      map_zero' := rfl
      map_add' _ _ := rfl : Additive (G.oneCochains (Multiplicative A)) →+ (G.Dart → A)}
    (fun _ _ h ↦ oneCochains_additive_ext (congrFun h))
    fun _ _ ↦ rfl

/-- The **values on darts** of an additive cochain, as a linear map. -/
def oneCochainsValues : Additive (G.oneCochains (Multiplicative A)) →ₗ[R] (G.Dart → A) where
  toFun σ d := ((σ.toMul : G.Dart → Multiplicative A) d).toAdd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {G R A}

/-- The value function of an additive cochain records its values on darts. -/
@[simp]
theorem oneCochainsValues_apply (σ : Additive (G.oneCochains (Multiplicative A))) (d : G.Dart) :
    G.oneCochainsValues R A σ d = ((σ.toMul : G.Dart → Multiplicative A) d).toAdd :=
  (rfl)

/-- An additive cochain is determined by its values on darts. -/
theorem oneCochainsValues_injective : Function.Injective (G.oneCochainsValues R A) :=
  fun _ _ h ↦ oneCochains_additive_ext (congrFun h)

/-- The value of a scalar multiple of an additive cochain is the scalar multiple of its value. -/
@[simp]
theorem toAdd_smul_oneCochains_apply (r : R) (σ : Additive (G.oneCochains (Multiplicative A)))
    (d : G.Dart) :
    (((r • σ).toMul : G.Dart → Multiplicative A) d).toAdd =
      r • ((σ.toMul : G.Dart → Multiplicative A) d).toAdd :=
  (rfl)

/-- The value of an additive cochain on a reversed dart is the negative of its value. -/
theorem oneCochainsValues_symm (σ : Additive (G.oneCochains (Multiplicative A))) (d : G.Dart) :
    G.oneCochainsValues R A σ d.symm = -G.oneCochainsValues R A σ d := by
  simp

/-- **The values of cochains are the antisymmetric functions on darts.** A function on darts is
the value function of an additive cochain exactly when reversing a dart negates its value. -/
theorem mem_range_oneCochainsValues_iff {c : G.Dart → A} :
    c ∈ LinearMap.range (G.oneCochainsValues R A) ↔ ∀ d : G.Dart, c d.symm = -c d := by
  refine ⟨?_, fun hc ↦ ⟨.ofMul ⟨fun d ↦ .ofAdd (c d), mem_oneCochains_iff.2 fun d ↦ by
    simp [hc d]⟩, rfl⟩⟩
  rintro ⟨σ, rfl⟩ d
  exact oneCochainsValues_symm σ d

variable (G R A)

/-- The **coboundary** of a function `f` on the vertices, as a linear map to additive cochains:
its value on a dart is the value of `f` at the target minus the value at the source. -/
def coboundaryLinear : (V → A) →ₗ[R] Additive (G.oneCochains (Multiplicative A)) where
  toFun f := .ofMul (G.coboundary (Multiplicative A) (Multiplicative.ofAdd ∘ f))
  map_add' f g := by ext; simp [sub_add_sub_comm]
  map_smul' r f := by ext; simp [smul_sub]

variable {G R A}

/-- The linear coboundary is the coboundary of the function with multiplicatively written
values. -/
theorem coboundaryLinear_apply (f : V → A) :
    G.coboundaryLinear R A f =
      .ofMul (G.coboundary (Multiplicative A) (Multiplicative.ofAdd ∘ f)) :=
  (rfl)

/-- The value of the linear coboundary of `f` on a dart is `f` at its target minus `f` at its
source. -/
@[simp]
theorem toAdd_coboundaryLinear_apply (f : V → A) (d : G.Dart) :
    (((G.coboundaryLinear R A f).toMul : G.Dart → Multiplicative A) d).toAdd =
      f d.snd - f d.fst := by
  simp [coboundaryLinear_apply]

/-- An additive cochain lies in the range of the linear coboundary exactly when it lies in the
range of the coboundary. -/
theorem mem_range_coboundaryLinear_iff {σ : Additive (G.oneCochains (Multiplicative A))} :
    σ ∈ LinearMap.range (G.coboundaryLinear R A) ↔
      σ.toMul ∈ (G.coboundary (Multiplicative A)).range :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨Multiplicative.ofAdd ∘ f, congrArg Additive.toMul hf⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨Multiplicative.toAdd ∘ φ, congrArg Additive.ofMul hφ⟩⟩

namespace FirstCohomology

variable (G R A)

/-- Scalar multiplication on first cohomology: the class of a cochain is sent to the class of its
pointwise scalar multiple, which is well defined since scalar multiples of coboundaries are
coboundaries. -/
instance : SMul R (Additive (G.FirstCohomology (Multiplicative A))) where
  smul r x := .ofMul (lift ((mk G (Multiplicative A)).comp (MonoidHom.toAdditive.symm
      (DistribSMul.toAddMonoidHom (Additive (G.oneCochains (Multiplicative A))) r)))
    (by
      rintro _ ⟨φ, rfl⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, mk_eq_one_iff]
      refine ⟨Multiplicative.ofAdd ∘ (r • (Multiplicative.toAdd ∘ φ)), ?_⟩
      exact congrArg Additive.toMul ((G.coboundaryLinear R A).map_smul r _))
    x.toMul)

variable {G R A} in
/-- The scalar multiple of the class of a cochain is the class of its scalar multiple. -/
theorem smul_ofMul_mk (r : R) (σ : Additive (G.oneCochains (Multiplicative A))) :
    r • Additive.ofMul (mk G (Multiplicative A) σ.toMul) =
      .ofMul (mk G (Multiplicative A) (r • σ).toMul) := by
  -- The scalar action is defined through `lift`, so unfold it to reach `lift_mk`.
  simp only [HSMul.hSMul, SMul.smul, toMul_ofMul, lift_mk, MonoidHom.comp_apply,
    MonoidHom.toAdditive_symm_apply_apply, DistribSMul.toAddMonoidHom_apply]

/-- Every class of additive first cohomology is the class of an additive cochain. -/
theorem toAdditive_mk_surjective :
    Function.Surjective (MonoidHom.toAdditive (mk G (Multiplicative A))) := fun x ↦
  (mk_surjective x.toMul).imp fun _ h ↦ congrArg Additive.ofMul h

instance : Module R (Additive (G.FirstCohomology (Multiplicative A))) :=
  Function.Surjective.module R (MonoidHom.toAdditive (mk G (Multiplicative A)))
    (toAdditive_mk_surjective G A) fun r σ ↦ (smul_ofMul_mk r σ).symm

/-- The **cohomology class** of an additive cochain, as a linear map. -/
def mkLinear :
    Additive (G.oneCochains (Multiplicative A)) →ₗ[R]
      Additive (G.FirstCohomology (Multiplicative A)) where
  toFun σ := .ofMul (mk G (Multiplicative A) σ.toMul)
  map_add' _ _ := congrArg Additive.ofMul (map_mul _ _ _)
  map_smul' r σ := (smul_ofMul_mk r σ).symm

variable {G R A}

/-- The linear class map is the class map on the underlying multiplicative cochains. -/
theorem mkLinear_apply (σ : Additive (G.oneCochains (Multiplicative A))) :
    mkLinear G R A σ = .ofMul (mk G (Multiplicative A) σ.toMul) :=
  (rfl)

/-- Every class of first cohomology is the class of an additive cochain. -/
theorem mkLinear_surjective : Function.Surjective (mkLinear G R A) :=
  toAdditive_mk_surjective G A

/-- The kernel of the linear class map is the range of the linear coboundary. -/
@[simp]
theorem ker_mkLinear :
    LinearMap.ker (mkLinear G R A) = LinearMap.range (G.coboundaryLinear R A) := by
  ext σ
  rw [LinearMap.mem_ker, mkLinear_apply, ← ofMul_one, Additive.ofMul.injective.eq_iff,
    mk_eq_one_iff, mem_range_coboundaryLinear_iff, MonoidHom.mem_range]

/-- The class of the linear coboundary of a function on the vertices is zero. -/
@[simp]
theorem mkLinear_coboundaryLinear (f : V → A) :
    mkLinear G R A (G.coboundaryLinear R A f) = 0 :=
  by rw [← LinearMap.mem_ker, ker_mkLinear]; exact LinearMap.mem_range_self _ f

/-- Two additive cochains have the same class exactly when they differ by the linear coboundary
of a function on the vertices. -/
theorem mkLinear_eq_mkLinear_iff {σ τ : Additive (G.oneCochains (Multiplicative A))} :
    mkLinear G R A σ = mkLinear G R A τ ↔ ∃ f : V → A, τ = σ + G.coboundaryLinear R A f := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ker_mkLinear, LinearMap.mem_range]
  exact exists_congr fun f ↦ by rw [eq_sub_iff_add_eq', eq_comm]

end FirstCohomology

end SimpleGraph
